/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Approximation.CalibratedLaws
import LSV.Heston.Estimates.OccupationPriceBudget
import LSV.Heston.Limits.StoppedPaths
import LSV.PlanarPathOccupationL1
import LSV.BoundedStoppedDriftTightness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Path estimates for the selected Heston approximation laws. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open OriginalLSVCoefficientValues HestonPreparation

private abbrev Path (T : ℝ) := C(Icc (0 : ℝ) T, ℝ × ℝ)

/-- The selected G0 path law at each regularisation index. -/
def approximationPathLaw {A : LocalVariance} {P : CIRParameters}
    {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) : ProbabilityMeasure (Path A.T) :=
  G.sde.covarianceLaw.pathLaw

private theorem approximation_occupation_pullback
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Measurable F) :
    let Q := approximationPathLaw G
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

private theorem first_moment_of_power {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (s : ℝ) (hs : 1 < s) (hi : Integrable (fun w => |f w|^s) μ) :
    Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hi).mono' hf.aestronglyMeasurable ?_
  apply ae_of_all
  intro w
  rw [Real.norm_eq_abs]
  by_cases hw : |f w| ≤ 1
  · exact hw.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · exact (Real.self_le_rpow_of_one_le (le_of_not_ge hw) hs.le).trans
      (le_add_of_nonneg_left zero_le_one)

private def clipRadius (m : ℕ) : ℝ := (m : ℝ)+1

private theorem clipRadius_pos (m : ℕ) : 0 < clipRadius m := by
  unfold clipRadius
  positivity

private theorem clip_error_tendsto (s B : ℝ) (hs : 1 < s) :
    Tendsto (fun m => B*clipRadius m^(1-s)) atTop (𝓝 0) := by
  have hm : Tendsto clipRadius atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have he : Tendsto (fun x : ℝ => x^(1-s)) atTop (𝓝 0) := by
    rw [show 1-s = -(s-1) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hs)
  have ht := (he.comp hm).const_mul B
  rw [mul_zero] at ht
  exact ht

/-- Variance clipping uses finite energy of the original integral and bounds
its maximal residual on the original probability space. -/
theorem diffusion_paths_tight
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω]
    (Q : ℕ → ProbabilityMeasure Ω)
    (ℱ : ℕ → Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : ∀ n, relativeCompletedFiltration (Q n : Measure Ω) (ℱ n) = ℱ n)
    (W f : ℕ → Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : ∀ n, FiniteHorizonBrownian d.T hT.le (Q n : Measure Ω) (ℱ n) (W n))
    (hc : ∀ n ω, Continuous (W n · ω))
    (hf : ∀ n, IsStronglyProgressive (ℱ n) (f n))
    (hpos : ∀ n t ω, 0 ≤ f n t ω)
    (I : ℕ → Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hI : ∀ n, d.IsContinuousLocalUnitClockItoIntegral hT.le (Q n : Measure Ω) (ℱ n)
      (W n) (d.progressiveRealExtension hT.le (fun t ω => Real.sqrt (f n t ω))) (I n))
    (s B : ℝ) (hs : 1 < s)
    (hp : ∀ n,
      let σ := (Q n : Measure Ω).prod (activeTimeMeasure d.T)
      let f' := fun w : Ω × ℝ => d.progressiveRealExtension hT.le (f n) w.2 w.1
      Integrable (fun w => f' w ^ s) σ ∧ (∫ w, f' w ^ s ∂σ) ≤ B) :
    IsTightMeasureSet (range (fun n => (Q n : Measure Ω).map (I n))) := by
  let : Fact ((0 : ℝ) ≤ d.T) := ⟨hT.le⟩
  let σ := fun n => (Q n : Measure Ω).prod (activeTimeMeasure d.T)
  let F := fun n (w : Ω × ℝ) => d.progressiveRealExtension hT.le (f n) w.2 w.1
  let U := fun n t ω => Real.sqrt (f n t ω)
  let V := fun m n t ω => Real.sqrt (min (f n t ω) (clipRadius m))
  have hU (n : ℕ) : IsStronglyProgressive (ℱ n) (U n) :=
    fun t => (hf n t).measurable.sqrt.stronglyMeasurable
  have hV (m n : ℕ) : IsStronglyProgressive (ℱ n) (V m n) :=
    fun t => ((hf n t).measurable.min measurable_const).sqrt.stronglyMeasurable
  have hVm (m n : ℕ) (t : Icc (0 : ℝ) d.T) (ω : Ω) : |V m n t ω| ≤ Real.sqrt (clipRadius m) := by
    change |Real.sqrt (min (f n t ω) (clipRadius m))| ≤ _
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  have hF (n : ℕ) : Measurable (F n) :=
    (d.progressiveRealExtension_measurable hT.le (ℱ n) (f n) (hf n)).comp measurable_swap
  have hF0 (n : ℕ) (w : Ω × ℝ) : 0 ≤ F n w := hpos n _ _
  have hE (n : ℕ) : MemLp (fun w : Ω × ℝ =>
      d.progressiveRealExtension hT.le (U n) w.2 w.1) 2 (σ n) := by
    change MemLp (fun w => Real.sqrt (F n w)) 2 (σ n)
    apply (memLp_two_iff_integrable_sq (hF n).sqrt.aestronglyMeasurable).2
    simpa only [Real.sq_sqrt (hF0 n _), Pi.pow_apply] using
      first_moment_of_power (σ n) (F n) (hF n) s hs (by
        have h := (hp n).1
        exact h.congr (ae_of_all _ (fun w => by
          change F n w ^ s = |F n w| ^ s
          rw [abs_of_nonneg (hF0 n w)])))
  have hpiece (m n : ℕ) := full_horizon_residual d hT (Q n : Measure Ω) (ℱ n)
    (hcomplete n) (W n) (U n) (V m n) (hW n).martingale (hW n).square_martingale
    (hW n).memLp_two (hc n) (hU n) (hV m n) (hE n) _ (Real.sqrt_nonneg _) (hVm m n)
    (I n) (hI n)
  choose Y hY hresI hres using hpiece
  have hYm (m n : ℕ) : Measurable (Y m n) := (hY m n).measurable_integral
  have hQ (m : ℕ) : IsTightMeasureSet (range (fun n => (Q n : Measure Ω).map (Y m n))) := by
    let f' := fun n t ω => d.progressiveRealExtension hT.le (f n) t ω
    have hh (n : ℕ) :
        (fun t ω => Real.sqrt (clip (clipRadius m) (f' n t ω-0)+0)) =
          d.progressiveRealExtension hT.le (V m n) := by
      funext t ω
      dsimp only [V,f',OriginalLSVCoefficientValues.progressiveRealExtension]
      rw [sub_zero,add_zero,clip,max_eq_right]
      exact (neg_nonpos.mpr (clipRadius_pos m).le).trans (le_min (hpos n _ _) (clipRadius_pos m).le)
    have ht := d.clipped_integral_path_laws_isTight hT Q ℱ W f'
      (fun _ _ => ⟨d.T,hT.le,le_rfl⟩) (Y m) (clipRadius m) (clipRadius_pos m).le
      (fun _ => 0) (fun _ => zero_le_one) (fun n => by rw [hh n]; exact hY m n)
    convert ht using 1
    ext ν
    simp only [mem_range]
    refine exists_congr (fun n => ?_)
    rw [ProbabilityMeasure.toMeasure_map]
  apply tight_of_uniform_square_approximation Q I (fun n => (hI n).measurable) Y hYm hQ
    (fun m => (4*B)*clipRadius m^(1-s)) (clip_error_tendsto s (4*B) hs)
  · intro m n
    simpa only [dist_eq_norm] using hresI m n
  · intro m n
    simp only [dist_eq_norm]
    have hb (w : Ω × ℝ) :
        (Real.sqrt (F n w)-Real.sqrt (min (F n w) (clipRadius m)))^2 ≤
          clipRadius m^(1-s)*F n w^s :=
      variance_clip_power_bound _ _ s (hF0 n w) (clipRadius_pos m) hs
    have hi := ((hp n).1).const_mul (clipRadius m^(1-s))
    have hm : Measurable (fun w => (Real.sqrt (F n w)-
        Real.sqrt (min (F n w) (clipRadius m)))^2) :=
      ((hF n).sqrt.sub (((hF n).min measurable_const).sqrt)).pow_const 2
    have hr := hi.mono' hm.aestronglyMeasurable
      (ae_of_all _ (fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb w))
    have hbound : (∫ w, (Real.sqrt (F n w)-Real.sqrt (min (F n w) (clipRadius m)))^2 ∂σ n)
        ≤ clipRadius m^(1-s)*B := by
      apply (integral_mono hr hi hb).trans
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hp n).2 (Real.rpow_nonneg (clipRadius_pos m).le _)
    apply (hres m n).trans
    change 4*(∫ w, (Real.sqrt (F n w)-Real.sqrt (min (F n w) (clipRadius m)))^2 ∂σ n) ≤ _
    calc
      _ ≤ 4*(clipRadius m^(1-s)*B) := mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = _ := by ring

private theorem primitive_paths_tight (T : ℝ) (hT : 0 < T)
    (Q : ℕ → ProbabilityMeasure (Path T))
    (F : ℕ → ℝ × (ℝ × ℝ) → ℝ) (hF : ∀ n, Measurable (F n))
    (R : ℝ) (hR : 0 ≤ R) (hb : ∀ n t z, ‖F n (t,z)‖ ≤ R) :
    ∃ B : ℕ → Path T → C(Icc (0 : ℝ) T, ℝ),
      (∀ n u t, B n u t = planarPathCoefficientIntegral (F n) T hT.le t u) ∧
      (∀ n, Measurable (B n)) ∧
      IsTightMeasureSet (range (fun n => (Q n : Measure (Path T)).map (B n))) := by
  let B := fun n (u : Path T) =>
    (⟨fun t : Icc (0 : ℝ) T => planarPathCoefficientIntegral (F n) T hT.le t u,
      planarPathCoefficientIntegral_continuous_time (F n) (hF n) R hR
        (ae_of_all _ (hb n)) T hT.le u⟩ : C(Icc (0 : ℝ) T, ℝ))
  have hBm (n : ℕ) : Measurable (B n) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact planarPathCoefficientIntegral_measurable T hT.le (F n) (hF n) t
  refine ⟨B,fun _ _ _ => rfl,hBm,?_⟩
  let Qb := fun n => (Q n).map (B n)
  let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0,by infer_instance⟩
  have hinit (n : ℕ) : (Qb n).map (fun g => g ⟨0,le_rfl,hT.le⟩) = μ₀ := by
    apply Subtype.ext
    change ((Q n : Measure (Path T)).map (B n)).map (fun g => g ⟨0,le_rfl,hT.le⟩) = _
    rw [Measure.map_map (ContinuousMap.measurable_eval _) (hBm n)]
    have hz : (fun u => B n u ⟨0,le_rfl,hT.le⟩) = (fun _ => 0) := by
      funext u
      simp [B,planarPathCoefficientIntegral]
    exact (Measure.map_congr (ae_of_all _ (congrFun hz))).trans (by simp [Measure.map_const,μ₀])
  have ht := continuousPath_finiteHorizon_isTight_of_fourth_moment T hT Qb μ₀
    (R^4*T^2) (by positivity) hinit (by
      intro n s t
      change (∫⁻ g, ENNReal.ofReal ((g t-g s)^4) ∂(Q n : Measure (Path T)).map (B n)) ≤ _
      rw [lintegral_map (by fun_prop) (hBm n)]
      have hfour (u : Path T) : (B n u t-B n u s)^4 ≤ R^4*T^2*(t.1-s.1)^2 := by
        have hinc := planarPathCoefficientIntegral_time_bound (F n) (hF n) R (ae_of_all _ (hb n))
          T hT.le s t s.2.1 t.2.1 u
        have hdt : |t.1-s.1| ≤ T :=
          abs_le.mpr ⟨by linarith [s.2.2,t.2.1], by linarith [s.2.1,t.2.2]⟩
        have hp := pow_le_pow_left₀ (abs_nonneg _) hinc 4
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdt 2
        have habs4 (x : ℝ) : |x|^4=x^4 := by nlinarith [sq_abs x,sq_nonneg (x^2)]
        rw [habs4] at hp
        rw [sq_abs] at hsq
        calc
          _ ≤ (R*|t.1-s.1|)^4 := hp
          _ = R^4*(t.1-s.1)^2*(t.1-s.1)^2 := by rw [mul_pow,habs4]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg _)
      exact (lintegral_mono (fun u => ENNReal.ofReal_le_ofReal (hfour u))).trans_eq (by simp))
  convert ht using 1
  ext ν
  simp only [mem_range]
  refine exists_congr (fun n => ?_)
  rw [ProbabilityMeasure.toMeasure_map]

/-- An integrable drift power above one gives tightness of its path primitives. -/
theorem drift_paths_tight (T : ℝ) (hT : 0 < T)
    (Q : ℕ → ProbabilityMeasure (Path T)) (F : ℕ → ℝ × (ℝ × ℝ) → ℝ)
    (hF : ∀ n, Measurable (F n)) (s B : ℝ) (hs : 1 < s)
    (hp : ∀ n,
      let σ := (Q n : Measure (Path T)).prod (activeTimeMeasure T)
      let f' := fun w : Path T × ℝ => F n (w.2, w.1 (scalarTimeClamp T hT.le w.2))
      Integrable (fun w => |f' w|^s) σ ∧ (∫ w, |f' w|^s ∂σ) ≤ B)
    (X : ℕ → Path T → C(Icc (0 : ℝ) T, ℝ)) (hX : ∀ n, Measurable (X n))
    (heq : ∀ n, ∀ᵐ u ∂(Q n : Measure (Path T)), ∀ t,
      X n u t = planarPathCoefficientIntegral (F n) T hT.le t u) :
    IsTightMeasureSet (range (fun n => (Q n : Measure (Path T)).map (X n))) := by
  apply isTight_of_uniform_approximation_in_probability Q X hX
  intro r δ hr hδ
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (clip_error_tendsto s B hs)) (δ*r) (mul_pos hδ hr))
  let R := clipRadius m
  have hR : 0 < R := clipRadius_pos m
  let Fc := fun n w => scalarClip R (F n w)
  have hc (n : ℕ) : Measurable (Fc n) :=
    measurable_const.max (measurable_const.min (hF n))
  have hb (n : ℕ) (t : ℝ) (z : ℝ × ℝ) : ‖Fc n (t,z)‖ ≤ R :=
    scalarClip_bound R hR.le _
  obtain ⟨Y,hY,hYm,hYt⟩ := primitive_paths_tight T hT Q Fc hc R hR.le hb
  refine ⟨Y,hYm,hYt,?_⟩
  intro n
  let σ := (Q n : Measure (Path T)).prod (activeTimeMeasure T)
  let A := fun w : Path T × ℝ => (w.2,w.1 (scalarTimeClamp T hT.le w.2))
  have hA : Measurable A := by dsimp [A]; fun_prop
  let f := F n ∘ A
  let fc := Fc n ∘ A
  let E := fun w : Path T × ℝ => R^(1-s)*|f w|^s
  have hf : Measurable f := (hF n).comp hA
  have hfc : Measurable fc := (hc n).comp hA
  have hi := first_moment_of_power σ f hf s hs (hp n).1
  have hic : Integrable fc σ :=
    (integrable_const R).mono' hfc.aestronglyMeasurable (ae_of_all _ (fun w => hb n _ _))
  have hiE : Integrable E σ := (hp n).1.const_mul _
  have hE0 (w : Path T × ℝ) : 0 ≤ E w :=
    mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hE (u : Path T) (t : ℝ) : |f (u,t)-fc (u,t)| ≤ E (u,t) :=
    signed_clip_power_bound _ R s hR hs
  have hdist : ∀ᵐ u ∂(Q n : Measure (Path T)), dist (X n u) (Y n u) ≤
      ∫ t,E (u,t) ∂activeTimeMeasure T := by
    filter_upwards [hi.prod_right_ae,hic.prod_right_ae,hiE.prod_right_ae,heq n] with u hu hcu heu hXu
    rw [dist_eq_norm]
    have hn : 0 ≤ ∫ t,E (u,t) ∂activeTimeMeasure T := integral_nonneg (fun _ => hE0 _)
    apply (ContinuousMap.norm_le _ hn).mpr
    intro t
    change |X n u t-Y n u t| ≤ _
    rw [hXu t,hY n u t]
    have hsub : Ioc 0 t.1 ⊆ Ioc 0 T := Ioc_subset_Ioc_right t.2.2
    have hu' := hu.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hcu' := hcu.mono_measure (Measure.restrict_mono hsub le_rfl)
    change |(∫ v in Ioc 0 t.1,f (u,v))-(∫ v in Ioc 0 t.1,fc (u,v))| ≤ _
    rw [← integral_sub hu' hcu',← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le ((heu.mono_measure (Measure.restrict_mono hsub le_rfl)))
      (ae_of_all _ (fun v => by rw [Real.norm_eq_abs]; exact hE u v))).trans
      (setIntegral_mono_set heu (ae_of_all _ (fun _ => hE0 _)) (Eventually.of_forall hsub))
  have hIm : Integrable (fun u => dist (X n u) (Y n u)) (Q n : Measure (Path T)) :=
    hiE.integral_prod_left.mono' ((hX n).dist (hYm n)).aestronglyMeasurable
      (hdist.mono (fun u hu => by
        change ‖dist (X n u) (Y n u)‖ ≤ _
        rw [Real.norm_of_nonneg dist_nonneg]
        exact hu))
  have hB : (∫ u, dist (X n u) (Y n u) ∂(Q n : Measure (Path T))) ≤ R^(1-s)*B := by
    apply (integral_mono_ae hIm hiE.integral_prod_left hdist).trans
    rw [← integral_prod E hiE,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hp n).2 (Real.rpow_nonneg hR.le _)
  have hsmall : R^(1-s)*B ≤ δ*r := by
    have hh := hm m le_rfl
    rw [Real.dist_eq,sub_zero] at hh
    exact (mul_comm _ _).le.trans ((le_abs_self _).trans hh.le)
  let g := fun u => ENNReal.ofReal (dist (X n u) (Y n u))
  have hg : Measurable g := (((hX n).dist (hYm n))).ennreal_ofReal
  have hr0 : ENNReal.ofReal r ≠ 0 := by positivity
  have hmarkov := meas_ge_le_lintegral_div (μ:=(Q n : Measure (Path T))) hg.aemeasurable
    hr0 ENNReal.ofReal_ne_top
  have hsub : {u | r<dist (X n u) (Y n u)} ⊆ {u | ENNReal.ofReal r ≤ g u} :=
    fun u hu => ENNReal.ofReal_le_ofReal (le_of_lt hu)
  apply (measure_mono hsub).trans (hmarkov.trans ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hIm (ae_of_all _ (fun _ => dist_nonneg))]
  apply (ENNReal.div_le_iff hr0 ENNReal.ofReal_ne_top).2
  rw [← ENNReal.ofReal_mul hδ.le]
  exact ENNReal.ofReal_le_ofReal (hB.trans hsmall)

private def pathVariance {A : LocalVariance} {P : CIRParameters}
    {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ} (G : G0Approximation A P μ n) (i : Fin 2) :
    ℝ × (ℝ × ℝ) → ℝ :=
  (G.curve.originalPathField G.fluxes).covariance
    (PlanarCoefficientField.coordinateCovarianceIndex i i)

private def pathDrift {A : LocalVariance} {P : CIRParameters}
    {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ} (G : G0Approximation A P μ n) (i : Fin 2) :
    ℝ × (ℝ × ℝ) → ℝ :=
  (G.curve.originalPathField G.fluxes).drift i

private theorem pathVariance_measurable {A : LocalVariance} {P : CIRParameters}
    {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ} (G : G0Approximation A P μ n) (i : Fin 2) :
    Measurable (pathVariance G i) :=
  (G.curve.originalPathField G.fluxes).covariance_measurable _

private theorem pathDrift_measurable {A : LocalVariance} {P : CIRParameters}
    {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ} (G : G0Approximation A P μ n) (i : Fin 2) :
    Measurable (pathDrift G i) :=
  (G.curve.originalPathField G.fluxes).drift_measurable _

private theorem approximation_path_power_budgets
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (s : ℝ) (hs : 1 < s)
    (budget : CIRGeneratorOccupationPowerBudgets A P μ hpos hprice s) :
    let G := g0_approximation_family A P μ hpos hprice
    let Q := fun n => approximationPathLaw (G n)
    let σ := fun n => (Q n : Measure (Path A.T)).prod (activeTimeMeasure A.T)
    let e := fun w : Path A.T × ℝ => (w.2, w.1 (scalarTimeClamp A.T A.T_pos.le w.2))
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ i : Fin 2,
      Integrable (fun w => (pathVariance (G n) i (e w))^s) (σ n) ∧
      (∫ w, (pathVariance (G n) i (e w))^s ∂σ n) ≤ B ∧
      Integrable (fun w => |pathDrift (G n) i (e w)|^s) (σ n) ∧
      (∫ w, |pathDrift (G n) i (e w)|^s ∂σ n) ≤ B := by
  intro G Q σ e
  have hs0 : 0 ≤ s := (zero_lt_one.trans hs).le
  obtain ⟨B,hB,h⟩ := budget
  refine ⟨B,hB,?_⟩
  intro n i
  have hvar i := approximation_occupation_pullback (G n) (fun w => pathVariance (G n) i w ^ s)
    ((pathVariance_measurable (G n) i).pow_const _)
  have hdr i := approximation_occupation_pullback (G n) (fun w => |pathDrift (G n) i w| ^ s)
    ((continuous_abs.measurable.comp (pathDrift_measurable (G n) i)).pow_const _)
  have hb (i : Fin 2) : Integrable (fun w => (pathVariance (G n) i (e w))^s) (σ n) ∧
      (∫ w, (pathVariance (G n) i (e w))^s ∂σ n) ≤ B := by
    refine ⟨(hvar i).1 ?_,(hvar i).2.le.trans ?_⟩
    · fin_cases i
      · exact (h n).1
      · exact (h n).2.2.1
    · fin_cases i
      · exact (h n).2.2.2.1
      · exact (h n).2.2.2.2.2
  refine ⟨(hb i).1,(hb i).2,?_⟩
  fin_cases i
  · have hdom : ∀ᵐ w ∂σ n, |pathDrift (G n) 0 (e w)|^s ≤ (pathVariance (G n) 0 (e w))^s := by
      have ht : ∀ᵐ w ∂σ n, w.2 ∈ Ioc 0 A.T :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [ht] with w hw
      let v := pathVariance (G n) 0 (e w)
      have hv : 0 ≤ v := ((G n).curve.effectiveVariance_positive (G n).fluxes (e w)
        ⟨hw.1.le,hw.2⟩).le
      change |-v/2|^s ≤ v^s
      apply Real.rpow_le_rpow (abs_nonneg _) _ hs0
      rw [abs_div,abs_neg,abs_of_nonneg hv,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hm : Measurable (fun w => |pathDrift (G n) 0 (e w)|^s) :=
      ((continuous_abs.measurable.comp (pathDrift_measurable (G n) 0)).pow_const _).comp (by dsimp [e]; fun_prop)
    have hi := (hb 0).1.mono' hm.aestronglyMeasurable (hdom.mono (fun w hw => by
      change ‖|pathDrift (G n) 0 (e w)|^s‖ ≤ _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hw))
    exact ⟨hi,(integral_mono_ae hi (hb 0).1 hdom).trans (hb 0).2⟩
  · exact ⟨(hdr 1).1 (h n).2.1,(hdr 1).2.le.trans (h n).2.2.2.2.1⟩

-- These certificates only use the time horizon of the coefficient record.
-- Unpacking them exposes the same grid, energy measure and stopped limits.
private theorem integral_on_same_horizon
    (A : LocalVariance) (P : CIRParameters) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) A.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) A.T → Ω → ℝ) (F : ℝ → Ω → ℝ)
    (I : Ω → C(Icc (0 : ℝ) A.T, ℝ))
    (h : (regularized_coefficients A P n).IsContinuousLocalUnitClockItoIntegral
      A.T_pos.le μ ℱ W F I) :
    (regularized_coefficients A P 0).IsContinuousLocalUnitClockItoIntegral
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
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
    (G : ∀ n : ℕ, G0Approximation A P μ n)
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2) :
    IsTightMeasureSet (range (fun n =>
      (approximationPathLaw (G n) : Measure (Path A.T)).map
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

private theorem approximation_path_laws_isTight
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (s : ℝ) (hs : 1 < s)
    (budget : CIRGeneratorOccupationPowerBudgets A P μ hpos hprice s) :
    IsTightMeasureSet (range (fun n =>
      (approximationPathLaw (g0_approximation_family A P μ hpos hprice n) :
        Measure (Path A.T)))) := by
  let Ω := Path A.T
  let J := Icc (0 : ℝ) A.T
  let G := g0_approximation_family A P μ hpos hprice
  let Q : ℕ → ProbabilityMeasure Ω := fun n => approximationPathLaw (G n)
  let d := regularized_coefficients A P 0
  let ℱ := fun n => relativeCompletedFiltration (Q n : Measure Ω) (planarNaturalPathFiltration A.T)
  let W := fun (i : Fin 2) n (t : J) (u : Ω) => ![(G n).sde.W,(G n).sde.B] i u t
  let I : Fin 2 → ℕ → Ω → C(J, ℝ) :=
    fun i n u => ![(G n).sde.priceIntegral,(G n).sde.factorIntegral] i u
  let f := fun (i : Fin 2) n (t : J) (u : Ω) => pathVariance (G n) i (t.1,u t)
  obtain ⟨B,_,hbudget⟩ := approximation_path_power_budgets A P μ hpos hprice s hs budget
  have hW (i : Fin 2) (n : ℕ) :
      FiniteHorizonBrownian A.T A.T_pos.le (Q n : Measure Ω) (ℱ n) (W i n) := by
    fin_cases i
    · exact (G n).sde.priceBrownian
    · exact (G n).sde.factorBrownian
  have hc (i : Fin 2) (n : ℕ) (u : Ω) : Continuous (W i n · u) :=
    (![ (G n).sde.W, (G n).sde.B ] i u).continuous
  have hf (i : Fin 2) (n : ℕ) : IsStronglyProgressive (ℱ n) (f i n) := by
    intro t
    exact (planarPathCoefficient_progressive A.T _ (pathVariance_measurable (G n) i) t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration _ _ t)))
  have hposf (i : Fin 2) (n : ℕ) (t : J) (u : Ω) : 0 ≤ f i n t u :=
    ((G n).curve.originalDiagonalDensity_positive (G n).fluxes i t u).le
  have hI (i : Fin 2) (n : ℕ) : d.IsContinuousLocalUnitClockItoIntegral A.T_pos.le (Q n : Measure Ω)
      (ℱ n) (W i n) (d.progressiveRealExtension A.T_pos.le (fun t u => Real.sqrt (f i n t u))) (I i n) := by
    fin_cases i
    · exact integral_on_same_horizon A P n (Q n : Measure Ω) (ℱ n)
        (W 0 n) _ (I 0 n) (G n).sde.priceIto
    · change d.IsContinuousLocalUnitClockItoIntegral A.T_pos.le (Q n : Measure Ω)
        (ℱ n) (W 1 n) (d.progressiveRealExtension A.T_pos.le (fun t u => Real.sqrt (f 1 n t u))) (I 1 n)
      have he : (fun (t : J) (u : Ω) => Real.sqrt (f 1 n t u)) =
          fun t u => (regularized_coefficients A P n).eta (t.1,(u t).2) := by
        funext t u
        change Real.sqrt (((regularized_coefficients A P n).eta (t.1,(u t).2))^2) = _
        exact Real.sqrt_sq (((regularized_coefficients A P n).eta_bounds t.1 t.2 (u t).2).1.le)
      have h := integral_on_same_horizon A P n (Q n : Measure Ω) (ℱ n)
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
        =ᵐ[σ] (fun w => (pathVariance (G n) i (e w))^s) := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := A.T)))] with w hw
      have ht := scalarTimeClamp_value A.T A.T_pos.le w.2 ⟨hw.1.le,hw.2⟩
      change (pathVariance (G n) i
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
      (approximation_initial_laws_tight G hpos) (constCoord i) (hcC i)
  let D := fun i n (u : Ω) => planarPathProjection A.T i u - X₀ i n u - I i n u
  have hDm (i : Fin 2) (n : ℕ) : Measurable (D i n) :=
    (((planarPathProjection_continuous A.T i).measurable).sub (hX₀ i n)).sub (hIm i n)
  have hDe (i : Fin 2) (n : ℕ) :
      ∀ᵐ u ∂(Q n : Measure Ω), ∀ t : J,
        D i n u t = planarPathCoefficientIntegral (pathDrift (G n) i) A.T A.T_pos.le t u := by
    filter_upwards [(G n).sde.equations] with u hu
    intro t
    fin_cases i
    · change (u t).1 - (u z₀).1 - (G n).sde.priceIntegral u t =
        planarPathCoefficientIntegral (fun w => -pathVariance (G n) 0 w/2) A.T A.T_pos.le t u
      simp only [planarPathCoefficientIntegral,integral_div,integral_neg]
      have h := (hu t).1
      change (u t).1 = (u z₀).1 -
        (∫ v in Ioc 0 t.1,pathVariance (G n) 0 (v,u (scalarTimeClamp A.T A.T_pos.le v)))/2 +
        (G n).sde.priceIntegral u t at h
      linarith
    · change (u t).2 - (u z₀).2 - (G n).sde.factorIntegral u t =
        planarPathCoefficientIntegral (pathDrift (G n) 1) A.T A.T_pos.le t u
      have h := (hu t).2
      change (u t).2 = (u z₀).2 +
        planarPathCoefficientIntegral (pathDrift (G n) 1) A.T A.T_pos.le t u +
        (G n).sde.factorIntegral u t at h
      linarith
  have htD (i : Fin 2) : IsTightMeasureSet (range (fun n => (Q n : Measure Ω).map (D i n))) :=
    drift_paths_tight A.T A.T_pos Q (fun n => pathDrift (G n) i)
      (fun n => pathDrift_measurable (G n) i) s B hs (fun n => (hbudget n i).2.2)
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

private theorem approximation_path_tightness_of_budget
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (s : ℝ) (hs : 1 < s)
    (budget : CIRGeneratorOccupationPowerBudgets A P μ hpos hprice s) :
    let G := g0_approximation_family A P μ hpos hprice
    let Q := fun n => approximationPathLaw (G n)
    IsTightMeasureSet (range (fun n => (Q n : Measure (Path A.T)))) ∧
    ∃ (L : ProbabilityMeasure (Path A.T)) (σ : ℕ → ℕ),
      StrictMono σ ∧ Tendsto (fun n => Q (σ n)) atTop (𝓝 L) ∧
      L.map (fun u => u ⟨0,le_rfl,A.T_pos.le⟩) = logInitialLaw μ := by
  intro G Q
  have ht := approximation_path_laws_isTight A P μ hpos hprice s hs budget
  refine ⟨ht,?_⟩
  have hc : IsCompact (closure (range Q)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply ht.subset
    rintro _ ⟨q,⟨n,rfl⟩,rfl⟩
    exact mem_range_self n
  obtain ⟨L,_,σ,hσ,hlim⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨L,σ,hσ,hlim,?_⟩
  let z₀ : Icc (0 : ℝ) A.T := ⟨0,le_rfl,A.T_pos.le⟩
  have hlim₀ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => Q (σ n)) L hlim (f := fun u => u z₀) (by fun_prop)
  have hinit (n : ℕ) : (Q (σ n)).map (fun u => u z₀) = clippedInitialLaw μ (σ n) :=
    (G (σ n)).sde.covarianceLaw.initial
  simp_rw [hinit] at hlim₀
  let I := initial_log_approximation μ hpos
  exact tendsto_nhds_unique hlim₀ (I.narrow.comp hσ.tendsto_atTop)

/-- The selected Heston laws are tight from any one positive-order initial
inverse moment, with all positive factor moments as in the existence theorem. -/
theorem approximation_path_tightness_of_initial_inverse_moment
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (α : ℝ) (hα : 0 < α)
    (hinit : Integrable (fun z : ℝ × ℝ => z.2^(-α)) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    let Q := fun n => approximationPathLaw (G n)
    IsTightMeasureSet (range (fun n => (Q n : Measure (Path A.T)))) ∧
    ∃ (L : ProbabilityMeasure (Path A.T)) (σ : ℕ → ℕ),
      StrictMono σ ∧ Tendsto (fun n => Q (σ n)) atTop (𝓝 L) ∧
      L.map (fun u => u ⟨0,le_rfl,A.T_pos.le⟩) = logInitialLaw μ := by
  obtain ⟨s,hs,budget⟩ := cir_generator_occupation_power_budgets_of_initial_moment
    A P μ hpos hprice hpositive α hα hinit
  exact approximation_path_tightness_of_budget A P μ hpos hprice s hs budget

/-- The selected Heston approximation path laws are tight and a single
subsequence converges narrowly to a law on the whole horizon. -/
theorem approximation_path_tightness
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    let Q := fun n => approximationPathLaw (G n)
    IsTightMeasureSet (range (fun n => (Q n : Measure (Path A.T)))) ∧
    ∃ (L : ProbabilityMeasure (Path A.T)) (σ : ℕ → ℕ),
      StrictMono σ ∧ Tendsto (fun n => Q (σ n)) atTop (𝓝 L) ∧
      L.map (fun u => u ⟨0,le_rfl,A.T_pos.le⟩) = logInitialLaw μ := by
  exact approximation_path_tightness_of_initial_inverse_moment A P μ hpos hprice hpositive
    1 zero_lt_one (hinverse 1 zero_lt_one P.one_lt_nu)

end
end LSV.Heston
