/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingGammaTests
import Foundations.Probability.GammaHardy
import Mathlib.MeasureTheory.Integral.Prod
import DufetelleMath.MathematicalFinance.CIRMeanEnergyProjection
import Mathlib.Topology.Sequences

/-! The vertical gamma Hardy inequalities in the compact core and the closed physical CIR graph. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set DufetelleMath.Probability
open scoped ContDiff ENNReal RealInnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace DufetelleMath.MathematicalFinance

private theorem integral_cirFactorWeight {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (heavy : Bool) (f : ℝ → ℝ) :
    (∫ y, f y ∂(gammaMeasure ν rate).withDensity
      (fun y => ENNReal.ofReal (if heavy then 1+y else 1))) =
      ∫ y, f y*((if heavy then 1+y else 1)*gammaPDFReal ν rate y) := by
  let σ (y : ℝ) := if heavy then 1+y else 1
  change (∫ y, f y ∂(gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (σ y))) =
    ∫ y, f y*(σ y*gammaPDFReal ν rate y)
  let γ := gammaMeasure ν rate
  have hσ : Continuous σ := by cases heavy <;> simp [σ] <;> fun_prop
  have hσ₀ : ∀ᵐ y ∂γ, 0 ≤ σ y := (ae_nonneg_gammaMeasure ν rate).mono fun y hy => by
    cases heavy <;> simp [σ]
    positivity
  rw [integral_withDensity_eq_integral_toReal_smul hσ.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ y, σ y * f y ∂γ := by
      apply integral_congr_ae
      filter_upwards [hσ₀] with y hy
      show (ENNReal.ofReal (σ y)).toReal • f y = σ y * f y
      rw [ENNReal.toReal_ofReal hy, smul_eq_mul]
    _ = _ := by
      unfold γ
      rw [gammaMeasure, show gammaPDF ν rate =
        (fun y => ENNReal.ofReal (gammaPDFReal ν rate y)) from rfl,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_gammaPDFReal ν rate).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change (ENNReal.ofReal (gammaPDFReal ν rate y)).toReal • (σ y * f y) = f y * (σ y * gammaPDFReal ν rate y)
        rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hν hr y), smul_eq_mul]
        ring

/-- The stationary and heavier factor pivots have the two explicit vertical
Hardy bounds for every compact interior spatial test. -/
theorem cirInteriorTest_hardy {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) (u : cirInteriorTests) :
    let μ := cirEnergyMeasure ν rate j heavy
    let M := ∫ z, (u.val z)^2 ∂μ
    let E := ∫ z, z.2*(fderiv ℝ u.val z (0,1))^2 ∂μ
    (∫ z, z.2*(u.val z)^2 ∂μ) ≤ (2*(if heavy then ν+1 else ν)/rate)*M+(4/rate^2)*E ∧
      (∫ z, (u.val z)^2/z.2 ∂μ) ≤ (2*rate/(ν-1))*M+(4/(ν-1)^2)*E := by
  intro μ M E
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let σ (y : ℝ) := if heavy then 1+y else 1
  let τ := γ.withDensity (fun y => ENNReal.ofReal (σ y))
  let : IsLocallyFiniteMeasure μ := cirEnergyMeasure_locallyFinite (by linarith : 0 < ν) hr j heavy
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  let : IsLocallyFiniteMeasure τ := IsLocallyFiniteMeasure.withDensity_ofReal
    (by cases heavy <;> simp [σ] <;> fun_prop)
  let U (z : ℝ × ℝ) := (u.val z)^2
  let V (z : ℝ × ℝ) := z.2*(fderiv ℝ u.val z (0,1))^2
  let A (z : ℝ × ℝ) := z.2*(u.val z)^2
  let B (z : ℝ × ℝ) := (u.val z)^2/z.2
  have hu : ContDiff ℝ ∞ u.val ∧ HasCompactSupport u.val ∧ tsupport u.val ⊆ {z : ℝ × ℝ | 0 < z.2} :=
    u.prop
  have sqComp {g : (ℝ × ℝ) → ℝ} (hg : HasCompactSupport g) :
      HasCompactSupport (fun z => (g z)^2) := by
    apply hg.mono'
    intro z hz
    apply subset_tsupport
    exact fun hg0 => hz (by simp [show g z = 0 from hg0])
  have iU : Integrable U μ := (hu.1.continuous.pow 2).integrable_of_hasCompactSupport (sqComp hu.2.1)
  have iV : Integrable V μ := (continuous_snd.mul
    (((hu.1.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)).integrable_of_hasCompactSupport
    (sqComp (hu.2.1.fderiv_apply (𝕜 := ℝ) (0,1))).mul_left
  have iA : Integrable A μ := (continuous_snd.mul (hu.1.continuous.pow 2)).integrable_of_hasCompactSupport
    (sqComp hu.2.1).mul_left
  have hB : tsupport B ⊆ tsupport u.val := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hn
    exact hz (by simp [B, image_eq_zero_of_notMem_tsupport hn])
  have cB : Continuous B := ContinuousOn.continuous_of_tsupport_subset
    ((hu.1.continuous.pow 2).continuousOn.div continuous_snd.continuousOn
      (fun _ hz => ne_of_gt hz)) (isOpen_lt continuous_const continuous_snd) (hB.trans hu.2.2)
  have iB : Integrable B μ := cB.integrable_of_hasCompactSupport
    (hu.2.1.of_isClosed_subset (isClosed_tsupport B) hB)
  have hSlice (x : ℝ) :
      (∫ y, A (x,y) ∂τ) ≤ (2*(if heavy then ν+1 else ν)/rate)*(∫ y, U (x,y) ∂τ) +
        (4/rate^2)*(∫ y, V (x,y) ∂τ) ∧
      (∫ y, B (x,y) ∂τ) ≤ (2*rate/(ν-1))*(∫ y, U (x,y) ∂τ) +
        (4/(ν-1)^2)*(∫ y, V (x,y) ∂τ) := by
    let f (y : ℝ) := u.val (x,y)
    have hφ : ContDiff ℝ ∞ (fun y : ℝ => (x,y)) := contDiff_const.prodMk contDiff_id
    have hf : ContDiff ℝ ∞ f := hu.1.comp hφ
    have hSub : tsupport f ⊆ Prod.snd '' tsupport u.val := by
      apply closure_minimal _ (hu.2.1.image continuous_snd).isClosed
      intro y hy
      by_contra hn
      exact hy (image_eq_zero_of_notMem_tsupport (f := u.val) (fun h => hn ⟨(x,y), h, rfl⟩))
    have hfC : HasCompactSupport f :=
      (hu.2.1.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) hSub
    have hfS : tsupport f ⊆ Ioi 0 := hSub.trans (by
      rintro _ ⟨z, hz, rfl⟩
      exact hu.2.2 hz)
    have hd (y : ℝ) : deriv f y = fderiv ℝ u.val (x,y) (0,1) :=
      (((hu.1.differentiable (by simp) (x,y)).hasFDerivAt).comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv
    have hν₀ : 0 < ν := by linarith
    have hτ (g : ℝ → ℝ) : (∫ y, g y ∂τ) = ∫ y, g y*(σ y*gammaPDFReal ν rate y) :=
      integral_cirFactorWeight hν₀ hr heavy g
    simp only [hτ, U, V, A, B, ← hd]
    cases heavy
    · simpa only [σ, Bool.false_eq_true, ↓reduceIte, one_mul, f] using
        DufetelleMath.Probability.gammaPDFReal_hardy_interior_core hν hr f hf hfC hfS
    · simpa only [σ, ↓reduceIte, f] using
        DufetelleMath.Probability.gammaPDFReal_one_add_factor_hardy_interior_core hν hr f hf hfC hfS
  change (∫ z, A z ∂w.prod τ) ≤ _ ∧ (∫ z, B z ∂w.prod τ) ≤ _
  change Integrable U (w.prod τ) at iU
  change Integrable V (w.prod τ) at iV
  change Integrable A (w.prod τ) at iA
  change Integrable B (w.prod τ) at iB
  dsimp only [M, E]
  change (∫ z, A z ∂w.prod τ) ≤
      _*(∫ z, U z ∂w.prod τ)+_*(∫ z, V z ∂w.prod τ) ∧
    (∫ z, B z ∂w.prod τ) ≤ _*(∫ z, U z ∂w.prod τ)+_*(∫ z, V z ∂w.prod τ)
  rw [integral_prod A iA, integral_prod B iB, integral_prod U iU, integral_prod V iV]
  constructor
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      (iU.integral_prod_left.const_mul _) (iV.integral_prod_left.const_mul _)]
    exact integral_mono iA.integral_prod_left
      ((iU.integral_prod_left.const_mul _).add (iV.integral_prod_left.const_mul _)) (fun x => (hSlice x).1)
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      (iU.integral_prod_left.const_mul _) (iV.integral_prod_left.const_mul _)]
    exact integral_mono iB.integral_prod_left
      ((iU.integral_prod_left.const_mul _).add (iV.integral_prod_left.const_mul _)) (fun x => (hSlice x).2)

private theorem memLp_multiplier_of_Lp_hardy_bound
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) {b : Z → ℝ}
    (hb : AEStronglyMeasurable b μ) (f : ℕ → Lp ℝ 2 μ) (g : Lp ℝ 2 μ)
    (hf : Tendsto f atTop (𝓝 g)) (C : ℕ → ℝ) (A : ℝ) (hC : Tendsto C atTop (𝓝 A))
    (hi : ∀ n, Integrable (fun z => (b z * f n z)^2) μ)
    (hB : ∀ n, (∫ z, (b z * f n z)^2 ∂μ) ≤ C n) :
    MemLp (fun z => b z * g z) 2 μ ∧ (∫ z, (b z * g z)^2 ∂μ) ≤ max A 0 := by
  let w (z : Z) := Real.toNNReal ((b z)^2)
  have hw : AEMeasurable w μ := (hb.aemeasurable.pow_const (2 : ℕ)).real_toNNReal
  have he (t : ℝ) (z : Z) :
      (w z : ℝ≥0∞) * ENNReal.ofReal (t^2) = ENNReal.ofReal ((b z * t)^2) := by
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    rfl
  have h := DufetelleMath.Probability.weighted_square_lintegral_le_of_tendstoInMeasure μ w hw
    (fun n z => f n z) g (fun n => (Lp.aestronglyMeasurable (f n)).aemeasurable)
    (tendstoInMeasure_of_tendsto_Lp hf) (fun n => ENNReal.ofReal (C n)) (ENNReal.ofReal A)
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hC) (fun n => by
      simp only [he]
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hB n))
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (hi n).1,
        ENNReal.ofReal_toReal]
      exact ne_of_lt ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mp (hi n).2))
  simp only [he] at h
  have hm : AEStronglyMeasurable (fun z => b z * g z) μ := hb.mul (Lp.aestronglyMeasurable g)
  have hn : ∀ᵐ z ∂μ, 0 ≤ (b z * g z)^2 := ae_of_all _ fun _ => sq_nonneg _
  have hg : HasFiniteIntegral (fun z => (b z * g z)^2) μ :=
    (hasFiniteIntegral_iff_ofReal hn).mpr (h.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, hg⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn (hm.pow 2)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq ENNReal.toReal_ofReal'

private theorem integral_cirGraphComponent_sq_eq_norm_sq {ν rate : ℝ} {μ : Measure (ℝ × ℝ)}
    [IsLocallyFiniteMeasure μ] (u : cirClosedEnergyGraph ν rate μ) (i : Fin 3) :
    (∫ z, (cirClosedEnergyGraph_component ν rate μ i u z)^2 ∂μ) =
      ‖cirClosedEnergyGraph_component ν rate μ i u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by simp [pow_two]

/-- Multiplication by the square root or the inverse square root of the
factor maps the closed physical graph into its pivot. The constants are the
ones from the compact gamma Hardy estimates. -/
theorem cirClosedEnergyGraph_hardy_multiplier {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy inverse : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let g := cirClosedEnergyGraph_component ν rate μ 0 u
    let dy := cirClosedEnergyGraph_component ν rate μ 2 u
    let b (z : ℝ × ℝ) := if inverse then (Real.sqrt z.2)⁻¹ else Real.sqrt z.2
    let a := if inverse then 2*rate/(ν-1) else 2*(if heavy then ν+1 else ν)/rate
    let c := if inverse then 4/(ν-1)^2 else 4/rate^2
    MemLp (fun z => b z * g z) 2 μ ∧
      (∫ z, (b z * g z)^2 ∂μ) ≤ a*‖g‖^2+c*‖dy‖^2 := by
  intro μ g dy b a c
  let jet := cirInteriorTestOnGraph ν rate μ
  let G := cirClosedEnergyGraph_component ν rate μ 0
  let D := cirClosedEnergyGraph_component ν rate μ 2
  have hb : Measurable b := by
    cases inverse
    · exact (Real.continuous_sqrt.comp continuous_snd).measurable
    · exact (Real.continuous_sqrt.comp continuous_snd).measurable.inv
  have hbc : ContinuousOn b {z : ℝ × ℝ | 0 < z.2} := by
    cases inverse
    · exact (Real.continuous_sqrt.comp continuous_snd).continuousOn
    · exact (Real.continuous_sqrt.comp continuous_snd).continuousOn.inv₀
        (fun _ hz => (Real.sqrt_pos.2 hz).ne')
  have hμ := cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy
  have hν₀ : 0 < ν := by linarith
  have ha : 0 ≤ a := by cases inverse <;> cases heavy <;> dsimp [a] <;> positivity
  have hc : 0 ≤ c := by cases inverse <;> dsimp [c] <;> positivity
  obtain ⟨q, hq, hLim⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_cirInteriorTestOnGraph ν rate μ u)
  choose v hv using hq
  have hv' (n : ℕ) : jet (v n) = q n := hv n
  let f (n : ℕ) := G (q n)
  let C (n : ℕ) := a*‖f n‖^2+c*‖D (q n)‖^2
  let A := a*‖g‖^2+c*‖dy‖^2
  have hF : Tendsto f atTop (𝓝 g) := G.continuous.continuousAt.tendsto.comp hLim
  have hD : Tendsto (fun n => D (q n)) atTop (𝓝 dy) := D.continuous.continuousAt.tendsto.comp hLim
  have hC : Tendsto C atTop (𝓝 A) :=
    (tendsto_const_nhds.mul (hF.norm.pow 2)).add (tendsto_const_nhds.mul (hD.norm.pow 2))
  have he (n : ℕ) : f n =ᵐ[μ] (v n).val := by
    have h := cirClosedEnergyGraph_component_on_test ν rate μ 0 (v n)
    change G (jet (v n)) =ᵐ[μ] (v n).val at h
    rwa [hv' n] at h
  have hd (n : ℕ) : (∫ z, z.2*(fderiv ℝ (v n).val z (0,1))^2 ∂μ) = ‖D (q n)‖^2 := by
    rw [← hv' n, ← integral_cirGraphComponent_sq_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [cirClosedEnergyGraph_component_on_test ν rate μ 2 (v n), hμ] with z hz hpos
    change D (jet (v n)) z = Real.sqrt z.2 * fderiv ℝ (v n).val z (0,1) at hz
    rw [hz, mul_pow, Real.sq_sqrt hpos.le]
  have hm (n : ℕ) : (∫ z, ((v n).val z)^2 ∂μ) = ‖f n‖^2 := by
    rw [show f n = G (q n) from rfl, ← integral_cirGraphComponent_sq_eq_norm_sq]
    exact integral_congr_ae ((he n).symm.mono fun _ h => congrArg (fun s : ℝ => s^2) h)
  have hI (n : ℕ) : Integrable (fun z => (b z * f n z)^2) μ := by
    let vₙ := (v n).val
    let H (z : ℝ × ℝ) := b z * vₙ z
    have hV : ContDiff ℝ ∞ vₙ ∧ HasCompactSupport vₙ ∧ tsupport vₙ ⊆ {z : ℝ × ℝ | 0 < z.2} :=
      (v n).prop
    have hS : tsupport H ⊆ tsupport vₙ := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro z hz
      by_contra hn
      exact hz (by simp [H, image_eq_zero_of_notMem_tsupport hn])
    have hH : Continuous H := (hbc.mul hV.1.continuous.continuousOn).continuous_of_tsupport_subset
      (isOpen_lt continuous_const continuous_snd) (hS.trans hV.2.2)
    have hComp : HasCompactSupport H :=
      hV.2.1.of_isClosed_subset (isClosed_tsupport _) hS
    have hi : Integrable (fun z => (H z)^2) μ :=
      (hH.memLp_of_hasCompactSupport (p := 2) (μ := μ) hComp).integrable_sq
    exact hi.congr ((he n).symm.mono fun _ hz => by simp only [H, vₙ, hz])
  have hB (n : ℕ) : (∫ z, (b z * f n z)^2 ∂μ) ≤ C n := by
    have h := cirInteriorTest_hardy hν hr j heavy (v n)
    dsimp only at h
    have h₀ : (∫ z, (b z * f n z)^2 ∂μ) =
        ∫ z, if inverse then ((v n).val z)^2/z.2 else z.2*((v n).val z)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [he n, hμ] with z hz hpos
      rw [hz, mul_pow]
      cases inverse <;> simp [b, Real.sq_sqrt hpos.le, inv_mul_eq_div]
    rw [h₀]
    cases inverse
    · simp only [Bool.false_eq_true, ↓reduceIte, C, a, c]
      rw [← hm n, ← hd n]
      exact h.1
    · simp only [↓reduceIte, C, a, c]
      rw [← hm n, ← hd n]
      exact h.2
  have hA : 0 ≤ A := add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hc (sq_nonneg _))
  simpa only [max_eq_left hA, A] using
    memLp_multiplier_of_Lp_hardy_bound μ hb.aestronglyMeasurable f g hF C A hC hI hB

private theorem norm_cirClosedEnergyGraph_component_le {ν rate : ℝ}
    {μ : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure μ]
    (i : Fin 3) (u : cirClosedEnergyGraph ν rate μ) :
    ‖cirClosedEnergyGraph_component ν rate μ i u‖ ≤ ‖u‖ := by
  let A := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one (fun ξ => by
    rw [one_mul]
    change ‖ξ.ofLp i‖ ≤ ‖ξ‖
    exact PiLp.norm_apply_le ξ i)
  change ‖A.compLpL 2 μ u.val‖ ≤ ‖u.val‖
  calc
    _ ≤ ‖A.compLpL 2 μ‖ * ‖u.val‖ := (A.compLpL 2 μ).le_opNorm u.val
    _ ≤ 1 * ‖u.val‖ :=
      mul_le_mul_of_nonneg_right ((A.norm_compLpL_le (p := 2) (μ := μ)).trans hA) (norm_nonneg _)
    _ = _ := one_mul _

/-- The two Hardy multipliers are continuous linear maps from the
closed price-factor energy graph to its physical pivot. -/
noncomputable def cirClosedEnergyGraph_hardyMul {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy inverse : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    let μ := cirEnergyMeasure ν rate j heavy
    cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ := by
  intro μ
  let G := cirClosedEnergyGraph_component ν rate μ 0
  let D := cirClosedEnergyGraph_component ν rate μ 2
  let b (z : ℝ × ℝ) := if inverse then (Real.sqrt z.2)⁻¹ else Real.sqrt z.2
  let a := if inverse then 2*rate/(ν-1) else 2*(if heavy then ν+1 else ν)/rate
  let c := if inverse then 4/(ν-1)^2 else 4/rate^2
  let h (u : cirClosedEnergyGraph ν rate μ) :=
    (cirClosedEnergyGraph_hardy_multiplier hν hr j heavy inverse u).1
  let L : cirClosedEnergyGraph ν rate μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun u := (h u).toLp (fun z => b z * G u z)
      map_add' u v := by
        rw [← MemLp.toLp_add (h u) (h v)]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add (G u) (G v)] with z hz
        change b z * G (u+v) z = b z * G u z + b z * G v z
        rw [map_add, hz, Pi.add_apply, mul_add]
      map_smul' t u := by
        change _ = t • _
        rw [← MemLp.toLp_const_smul t (h u)]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul t (G u)] with z hz
        change b z * G (t • u) z = t • (b z * G u z)
        rw [map_smul, hz, Pi.smul_apply, mul_smul_comm] }
  have hν₀ : 0 < ν := by linarith
  have ha : 0 ≤ a := by cases inverse <;> cases heavy <;> dsimp [a] <;> positivity
  have hc : 0 ≤ c := by cases inverse <;> dsimp [c] <;> positivity
  refine L.mkContinuous (Real.sqrt (a+c)) (fun u => ?_)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (add_nonneg ha hc), ← real_inner_self_eq_norm_sq, L2.inner_def]
  calc
    _ = ∫ z, (b z * G u z)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [(h u).coeFn_toLp] with z hz
      change L u z = b z * G u z at hz
      rw [real_inner_self_eq_norm_sq, hz, Real.norm_eq_abs, sq_abs]
    _ ≤ a*‖G u‖^2+c*‖D u‖^2 :=
      (cirClosedEnergyGraph_hardy_multiplier hν hr j heavy inverse u).2
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_cirClosedEnergyGraph_component_le 0 u) 2) ha)
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_cirClosedEnergyGraph_component_le 2 u) 2) hc)

/-- The bounded multiplier agrees almost everywhere with the ordinary
product of the state and the given weight. -/
theorem cirClosedEnergyGraph_hardyMul_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy inverse : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    cirClosedEnergyGraph_hardyMul hν hr j heavy inverse u =ᵐ[cirEnergyMeasure ν rate j heavy]
      fun z => (if inverse then (Real.sqrt z.2)⁻¹ else Real.sqrt z.2) *
        cirClosedEnergyGraph_component ν rate _ 0 u z :=
  ((cirClosedEnergyGraph_hardy_multiplier hν hr j heavy inverse u).1).coeFn_toLp

end DufetelleMath.MathematicalFinance
