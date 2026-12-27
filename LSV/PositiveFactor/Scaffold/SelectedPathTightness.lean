/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveEnergyAssembly
import LSV.PositiveFactor.Scaffold.CommonLaw
import LSV.Heston.Limits.PathTightness

/-! general positive factor, on the selected G0 family. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {A : LocalVariance} {P : PositiveParameters}

/- The clipping and tightness arguments for stochastic integrals and drift primitives are shared with Heston. -/
private abbrev Path (T : ℝ) := C(Icc (0 : ℝ) T, ℝ × ℝ)
def positiveSelectedPathLaw {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
    {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : SelectedG0 (F.coefficients n) A.T_pos μ n) : ProbabilityMeasure (Path A.T) :=
  G.sde.covarianceLaw.pathLaw

theorem positive_selected_occupation_pullback
    {A : LocalVariance} {P : PositiveParameters} {input : PositiveInput A P} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : SelectedG0 (input.coefficients n) A.T_pos μ n) (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Measurable F) :
    let Q := positiveSelectedPathLaw G
    let occ := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel G.curve.law G.curve.continuous
    let V := fun w : Path A.T × ℝ => F (w.2, w.1 (scalarTimeClamp A.T A.T_pos.le w.2))
    let σ := (Q : Measure (Path A.T)).prod (activeTimeMeasure A.T)
    (Integrable F occ → Integrable V σ) ∧ (∫ w, V w ∂σ) = ∫ w, F w ∂occ := by
  intro Q occ V σ
  let ev := fun w : ℝ × Path A.T => (w.1,w.2 (scalarTimeClamp A.T A.T_pos.le w.1))
  have hev : Measurable ev := by dsimp [ev]; fun_prop
  have he : occ = ((compactTimeMeasure A.T).prod (Q : Measure (Path A.T))).map ev := by
    rw [← planarPathOccupation_eq_map A.T A.T_pos.le Q]
    exact G.curve.occupation.trans G.sde.covarianceLaw.occupation.symm
  have hσ : Measure.map Prod.swap σ = (compactTimeMeasure A.T).prod (Q : Measure (Path A.T)) := by
    dsimp only [σ]
    rw [show activeTimeMeasure A.T = compactTimeMeasure A.T from restrict_Ioc_eq_restrict_Icc]
    exact Measure.prod_swap
  have hV : Measurable (F ∘ ev) := hF.comp hev
  constructor
  · intro hi
    rw [he] at hi
    have hi' := (integrable_map_measure hF.aestronglyMeasurable hev.aemeasurable).1 hi
    rw [← hσ] at hi'
    exact (integrable_map_measure hV.aestronglyMeasurable measurable_swap.aemeasurable).1 hi'
  · rw [he, integral_map_of_stronglyMeasurable hev hF.stronglyMeasurable]
    show _ = ∫ w, (F ∘ ev) w ∂(compactTimeMeasure A.T).prod (Q : Measure (Path A.T))
    rw [← hσ, integral_map_of_stronglyMeasurable measurable_swap hV.stronglyMeasurable]
    rfl

def positiveSelectedPathVariance {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
    {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ} (G : SelectedG0 (F.coefficients n) A.T_pos μ n) (i : Fin 2) :
    ℝ × (ℝ × ℝ) → ℝ :=
  (G.curve.originalPathField G.fluxes).covariance
    (PlanarCoefficientField.coordinateCovarianceIndex i i)

def positiveSelectedPathDrift {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
    {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ} (G : SelectedG0 (F.coefficients n) A.T_pos μ n) (i : Fin 2) :
    ℝ × (ℝ × ℝ) → ℝ :=
  (G.curve.originalPathField G.fluxes).drift i

theorem positiveSelectedPathVariance_measurable {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
    {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ} (G : SelectedG0 (F.coefficients n) A.T_pos μ n) (i : Fin 2) :
    Measurable (positiveSelectedPathVariance G i) :=
  (G.curve.originalPathField G.fluxes).covariance_measurable _

theorem positiveSelectedPathDrift_measurable {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
    {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ} (G : SelectedG0 (F.coefficients n) A.T_pos μ n) (i : Fin 2) :
    Measurable (positiveSelectedPathDrift G i) :=
  (G.curve.originalPathField G.fluxes).drift_measurable _

/-- Power budgets of the logarithmic generator, on the actual occupation. -/
def PositiveGeneratorPowerBudget (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (I : PositiveInitialData P μ) (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives) (s : ℝ) : Prop :=
  let G := F.selected μ I hDer
  ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
    let Q := (G n).curve
    let d := F.coefficients n
    let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
    let fA := fun w => (d.wholeSpaceEffectiveVariance Q.density w)^s
    let fb := fun w : ℝ × (ℝ × ℝ) => |d.b (w.1,w.2.2)|^s
    let fe := fun w : ℝ × (ℝ × ℝ) => (d.eta (w.1,w.2.2)^2)^s
    Integrable fA Ω ∧ Integrable fb Ω ∧ Integrable fe Ω ∧
      (∫ w, fA w ∂Ω) ≤ B ∧ (∫ w, fb w ∂Ω) ≤ B ∧ (∫ w, fe w ∂Ω) ≤ B

private theorem approximation_path_power_budgets
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (I₀ : PositiveInitialData P μ) (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (s : ℝ) (hs : 1 < s)
    (budget : PositiveGeneratorPowerBudget F μ I₀ hDer s) :
    let G := F.selected μ I₀ hDer
    let Q := fun n => positiveSelectedPathLaw (G n)
    let σ := fun n => (Q n : Measure (Path A.T)).prod (activeTimeMeasure A.T)
    let e := fun w : Path A.T × ℝ => (w.2, w.1 (scalarTimeClamp A.T A.T_pos.le w.2))
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ i : Fin 2,
      Integrable (fun w => (positiveSelectedPathVariance (G n) i (e w))^s) (σ n) ∧
      (∫ w, (positiveSelectedPathVariance (G n) i (e w))^s ∂σ n) ≤ B ∧
      Integrable (fun w => |positiveSelectedPathDrift (G n) i (e w)|^s) (σ n) ∧
      (∫ w, |positiveSelectedPathDrift (G n) i (e w)|^s ∂σ n) ≤ B := by
  intro G Q σ e
  have hs0 : 0 ≤ s := (zero_lt_one.trans hs).le
  obtain ⟨B,hB,h⟩ := budget
  refine ⟨B,hB,?_⟩
  intro n i
  have hvar i := positive_selected_occupation_pullback (G n) (fun w => positiveSelectedPathVariance (G n) i w ^ s)
    ((positiveSelectedPathVariance_measurable (G n) i).pow_const _)
  have hdr i := positive_selected_occupation_pullback (G n) (fun w => |positiveSelectedPathDrift (G n) i w| ^ s)
    ((continuous_abs.measurable.comp (positiveSelectedPathDrift_measurable (G n) i)).pow_const _)
  have hb (i : Fin 2) : Integrable (fun w => (positiveSelectedPathVariance (G n) i (e w))^s) (σ n) ∧
      (∫ w, (positiveSelectedPathVariance (G n) i (e w))^s ∂σ n) ≤ B := by
    refine ⟨(hvar i).1 ?_,(hvar i).2.le.trans ?_⟩
    · fin_cases i
      · exact (h n).1
      · exact (h n).2.2.1
    · fin_cases i
      · exact (h n).2.2.2.1
      · exact (h n).2.2.2.2.2
  refine ⟨(hb i).1,(hb i).2,?_⟩
  fin_cases i
  · have hdom : ∀ᵐ w ∂σ n, |positiveSelectedPathDrift (G n) 0 (e w)|^s ≤ (positiveSelectedPathVariance (G n) 0 (e w))^s := by
      have ht : ∀ᵐ w ∂σ n, w.2 ∈ Ioc 0 A.T :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [ht] with w hw
      let v := positiveSelectedPathVariance (G n) 0 (e w)
      have hv : 0 ≤ v := ((G n).curve.effectiveVariance_positive (G n).fluxes (e w)
        ⟨hw.1.le,hw.2⟩).le
      change |-v/2|^s ≤ v^s
      apply Real.rpow_le_rpow (abs_nonneg _) _ hs0
      rw [abs_div,abs_neg,abs_of_nonneg hv,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hm : Measurable (fun w => |positiveSelectedPathDrift (G n) 0 (e w)|^s) :=
      ((continuous_abs.measurable.comp (positiveSelectedPathDrift_measurable (G n) 0)).pow_const _).comp (by dsimp [e]; fun_prop)
    have hi := (hb 0).1.mono' hm.aestronglyMeasurable (hdom.mono (fun w hw => by
      change ‖|positiveSelectedPathDrift (G n) 0 (e w)|^s‖ ≤ _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hw))
    exact ⟨hi,(integral_mono_ae hi (hb 0).1 hdom).trans (hb 0).2⟩
  · exact ⟨(hdr 1).1 (h n).2.1,(hdr 1).2.le.trans (h n).2.2.2.2.1⟩

private theorem integral_on_same_horizon
    (A : LocalVariance) (input : PositiveInput A P) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) A.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) A.T → Ω → ℝ) (F : ℝ → Ω → ℝ)
    (I : Ω → C(Icc (0 : ℝ) A.T, ℝ))
    (h : (input.coefficients n).IsContinuousLocalUnitClockItoIntegral
      A.T_pos.le μ ℱ W F I) :
    (input.coefficients 0).IsContinuousLocalUnitClockItoIntegral
      A.T_pos.le μ ℱ W F I := by
  obtain ⟨σ,hσ,hmono,hend,hL⟩ := h
  refine ⟨σ,hσ,hmono,hend,
    ⟨hL.measurable_integral,hL.integral_adapted,hL.integral_martingale,?_,hL.integral_compensator⟩⟩
  intro k
  have hJ := hL.integral_property k
  refine ⟨hJ.integrand_measurable,hJ.integrand_memLp,hJ.integral_memLp,?_⟩
  obtain ⟨Fn,Jn,hg,ha,he,hc⟩ := hJ.approximation
  refine ⟨Fn,Jn,?_,ha,he,hc⟩
  intro j
  exact ⟨(hg j).integrand_measurable,(hg j).integrand_bounded,(hg j).integral_memLp,
    (hg j).approximation⟩

private theorem approximation_initial_laws_tight
    {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P} {μ : ProbabilityMeasure (ℝ × ℝ)}
    (G : ∀ n : ℕ, SelectedG0 (F.coefficients n) A.T_pos μ n)
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2) :
    IsTightMeasureSet (range (fun n =>
      (positiveSelectedPathLaw (G n) : Measure (Path A.T)).map
        (fun u => u ⟨0,le_rfl,A.T_pos.le⟩))) := by
  let I := initial_log_approximation μ hpos
  have hn : Tendsto (clippedInitialLaw μ) atTop (𝓝 (logInitialLaw μ)) := I.narrow
  let K := insert (logInitialLaw μ) (range (clippedInitialLaw μ))
  have hK : IsCompact K := hn.isCompact_insert_range
  have hct := isTightMeasureSet_of_isCompact_closure (S:=K)
    (by simpa only [hK.isClosed.closure_eq] using hK)
  apply hct.subset
  rintro _ ⟨n,rfl⟩
  refine ⟨clippedInitialLaw μ n,Or.inr (mem_range_self n),?_⟩
  exact congrArg (fun q : ProbabilityMeasure (ℝ × ℝ) => (q : Measure (ℝ × ℝ)))
    (G n).sde.covarianceLaw.initial.symm

theorem PositiveInput.selected_path_laws_isTight
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (I₀ : PositiveInitialData P μ) (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (s : ℝ) (hs : 1 < s)
    (budget : PositiveGeneratorPowerBudget F μ I₀ hDer s) :
    IsTightMeasureSet (range (fun n =>
      (positiveSelectedPathLaw (F.selected μ I₀ hDer n) :
        Measure (Path A.T)))) := by
  let Ω := Path A.T
  let J := Icc (0 : ℝ) A.T
  let G := F.selected μ I₀ hDer
  let Q : ℕ → ProbabilityMeasure Ω := fun n => positiveSelectedPathLaw (G n)
  let d := F.coefficients 0
  let ℱ := fun n => relativeCompletedFiltration (Q n : Measure Ω) (planarNaturalPathFiltration A.T)
  let W := fun (i : Fin 2) n (t : J) (u : Ω) => ![(G n).sde.W,(G n).sde.B] i u t
  let I : Fin 2 → ℕ → Ω → C(J, ℝ) :=
    fun i n u => ![(G n).sde.priceIntegral,(G n).sde.factorIntegral] i u
  let f := fun (i : Fin 2) n (t : J) (u : Ω) => positiveSelectedPathVariance (G n) i (t.1,u t)
  obtain ⟨B,_,hbudget⟩ := approximation_path_power_budgets F μ I₀ hDer s hs budget
  have hW (i : Fin 2) (n : ℕ) :
      FiniteHorizonBrownian A.T A.T_pos.le (Q n : Measure Ω) (ℱ n) (W i n) := by
    fin_cases i
    · exact (G n).sde.priceBrownian
    · exact (G n).sde.factorBrownian
  have hc (i : Fin 2) (n : ℕ) (u : Ω) : Continuous (W i n · u) :=
    (![ (G n).sde.W, (G n).sde.B ] i u).continuous
  have hf (i : Fin 2) (n : ℕ) : IsStronglyProgressive (ℱ n) (f i n) := by
    intro t
    exact (planarPathCoefficient_progressive A.T _ (positiveSelectedPathVariance_measurable (G n) i) t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration _ _ t)))
  have hposf (i : Fin 2) (n : ℕ) (t : J) (u : Ω) : 0 ≤ f i n t u :=
    ((G n).curve.originalDiagonalDensity_positive (G n).fluxes i t u).le
  have hI (i : Fin 2) (n : ℕ) : d.IsContinuousLocalUnitClockItoIntegral A.T_pos.le (Q n : Measure Ω)
      (ℱ n) (W i n) (d.progressiveRealExtension A.T_pos.le (fun t u => Real.sqrt (f i n t u))) (I i n) := by
    fin_cases i
    · exact integral_on_same_horizon A F n (Q n : Measure Ω) (ℱ n)
        (W 0 n) _ (I 0 n) (G n).sde.priceIto
    · change d.IsContinuousLocalUnitClockItoIntegral A.T_pos.le (Q n : Measure Ω)
        (ℱ n) (W 1 n) (d.progressiveRealExtension A.T_pos.le (fun t u => Real.sqrt (f 1 n t u))) (I 1 n)
      have he : (fun (t : J) (u : Ω) => Real.sqrt (f 1 n t u)) =
          fun t u => (F.coefficients n).eta (t.1,(u t).2) := by
        funext t u
        change Real.sqrt (((F.coefficients n).eta (t.1,(u t).2))^2) = _
        exact Real.sqrt_sq (((F.coefficients n).eta_bounds t.1 t.2 (u t).2).1.le)
      have h := integral_on_same_horizon A F n (Q n : Measure Ω) (ℱ n)
        (W 1 n) _ (I 1 n) (G n).sde.factorIto
      have hh := congrArg (d.progressiveRealExtension A.T_pos.le) he
      exact hh.symm ▸ h
  have hIm (i : Fin 2) (n : ℕ) : Measurable (I i n) := (hI i n).measurable
  have hIt (i : Fin 2) : IsTightMeasureSet (range (fun n => (Q n : Measure Ω).map (I i n))) := by
    apply diffusion_paths_tight d A.T_pos Q ℱ (fun n => relativeCompletedFiltration_idempotent _ _)
      (W i) (f i) (hW i) (hc i) (hf i) (hposf i) (I i) (hI i) s B hs
    intro n
    let σ := (Q n : Measure Ω).prod (activeTimeMeasure A.T)
    let e := fun w : Ω × ℝ => (w.2, w.1 (scalarTimeClamp A.T A.T_pos.le w.2))
    have he : (fun w : Ω × ℝ => (d.progressiveRealExtension A.T_pos.le (f i n) w.2 w.1)^s)
        =ᵐ[σ] (fun w => (positiveSelectedPathVariance (G n) i (e w))^s) := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := A.T)))] with w hw
      have ht := scalarTimeClamp_value A.T A.T_pos.le w.2 ⟨hw.1.le,hw.2⟩
      change (positiveSelectedPathVariance (G n) i
        ((scalarTimeClamp A.T A.T_pos.le w.2).1,w.1 (scalarTimeClamp A.T A.T_pos.le w.2)))^s = _
      rw [ht]
    exact ⟨(hbudget n i).1.congr he.symm,(integral_congr_ae he).le.trans (hbudget n i).2.1⟩
  let z₀ : J := ⟨0,le_rfl,A.T_pos.le⟩
  let constCoord := fun i (z : ℝ × ℝ) => ContinuousMap.const J (planarPathCoordinate i z)
  have hcC (i : Fin 2) : Continuous (constCoord i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (planarPathCoordinate_continuous i).comp continuous_fst
  let X₀ := fun i (_ : ℕ) (u : Ω) => constCoord i (u z₀)
  have hX₀ (i : Fin 2) (n : ℕ) : Measurable (X₀ i n) :=
    (hcC i).measurable.comp (ContinuousMap.measurable_eval _)
  have ht₀ (i : Fin 2) : IsTightMeasureSet (range (fun n => (Q n : Measure Ω).map (X₀ i n))) :=
    isTight_image_continuous Q (fun _ u => u z₀) (fun _ => ContinuousMap.measurable_eval _)
      (approximation_initial_laws_tight G I₀.factor_pos) (constCoord i) (hcC i)
  let D := fun i n (u : Ω) => planarPathProjection A.T i u - X₀ i n u - I i n u
  have hDm (i : Fin 2) (n : ℕ) : Measurable (D i n) :=
    (((planarPathProjection_continuous A.T i).measurable).sub (hX₀ i n)).sub (hIm i n)
  have hDe (i : Fin 2) (n : ℕ) :
      ∀ᵐ u ∂(Q n : Measure Ω), ∀ t : J,
        D i n u t = planarPathCoefficientIntegral (positiveSelectedPathDrift (G n) i) A.T A.T_pos.le t u := by
    filter_upwards [(G n).sde.equations] with u hu
    intro t
    fin_cases i
    · change (u t).1 - (u z₀).1 - (G n).sde.priceIntegral u t =
        planarPathCoefficientIntegral (fun w => -positiveSelectedPathVariance (G n) 0 w/2) A.T A.T_pos.le t u
      simp only [planarPathCoefficientIntegral,integral_div,integral_neg]
      have h := (hu t).1
      change (u t).1 = (u z₀).1 -
        (∫ v in Ioc 0 t.1,positiveSelectedPathVariance (G n) 0 (v,u (scalarTimeClamp A.T A.T_pos.le v)))/2 +
        (G n).sde.priceIntegral u t at h
      linarith
    · change (u t).2 - (u z₀).2 - (G n).sde.factorIntegral u t =
        planarPathCoefficientIntegral (positiveSelectedPathDrift (G n) 1) A.T A.T_pos.le t u
      have h := (hu t).2
      change (u t).2 = (u z₀).2 +
        planarPathCoefficientIntegral (positiveSelectedPathDrift (G n) 1) A.T A.T_pos.le t u +
        (G n).sde.factorIntegral u t at h
      linarith
  have htD (i : Fin 2) : IsTightMeasureSet (range (fun n => (Q n : Measure Ω).map (D i n))) :=
    drift_paths_tight A.T A.T_pos Q (fun n => positiveSelectedPathDrift (G n) i)
      (fun n => positiveSelectedPathDrift_measurable (G n) i) s B hs (fun n => (hbudget n i).2.2)
      (D i) (hDm i) (hDe i)
  have htCoord (i : Fin 2) : IsTightMeasureSet
      (range (fun n => (Q n : Measure Ω).map (planarPathProjection A.T i))) := by
    have h := isTight_image_add Q (fun n u => X₀ i n u+D i n u) (I i)
      (fun n => (hX₀ i n).add (hDm i n)) (hIm i)
      (isTight_image_add Q _ _ (hX₀ i) (hDm i) (ht₀ i) (htD i)) (hIt i)
    have he (n : ℕ) : (fun u => X₀ i n u+D i n u+I i n u) = planarPathProjection A.T i := by
      funext u
      dsimp [D]
      abel
    simpa only [he] using h
  have h := isTight_image_planar_join A.T Q (fun _ => planarPathProjection A.T 0)
    (fun _ => planarPathProjection A.T 1) (fun _ => (planarPathProjection_continuous A.T _).measurable)
    (fun _ => (planarPathProjection_continuous A.T _).measurable) (htCoord 0) (htCoord 1)
  have he : (fun u : Ω => (planarPathProjection A.T 0 u).prodMk (planarPathProjection A.T 1 u)) = id := by
    funext u
    ext t <;> rfl
  simpa only [he,Measure.map_id] using h


end
end LSV.PositiveFactor.Scaffold
