/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockOccupationVariation
import DufetelleMath.MathematicalFinance.VarianceClockFourthCoupling

/-! Uniform moment budgets for the variance-clock occupation expansion. -/

open LSV MeasureTheory ProbabilityTheory Set
open scoped Interval ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem lpNorm_two_eq_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (h : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = Real.sqrt (∫ ω, (f ω)^2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) h]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
  rw [← one_div,Real.sqrt_eq_rpow]

/-- The observation remainder has a deterministic time-uniform weight
budget from the uniform second and fourth fixed-time factor moments. -/
theorem varianceClock_occupationTaylor_weight_budget
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (V : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hVa : StronglyAdapted ℱ (fun t ω => V ω t))
    (hV₀ : ∀ ω t, 0 ≤ V ω t) {v₂ v₄ K L C : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hV₂ : ∀ t, MemLp (fun ω => V ω t) 2 μ)
    (hSecond : ∀ t, Real.sqrt (∫ ω,(V ω t)^2 ∂μ) ≤ v₂)
    (hV₄ : ∀ t, Integrable (fun ω => (V ω t)^4) μ)
    (hFourth : ∀ t, (∫ ω,(V ω t)^4 ∂μ) ≤ v₄^4) (t : Icc (0 : ℝ) d.T) :
    let W := fun ω => K*V ω t+L*(V ω t*(C*(∫ s in Ioc (0 : ℝ) t.val,V ω (scalarTimeClamp d.T hT.le s))))
    Real.sqrt (∫ ω,(W ω)^2 ∂μ) ≤ K*v₂+L*C*d.T*v₄^2 := by
  intro W
  let Vt := fun ω => V ω t
  let Q := fun ω => V ω t*(∫ s in Ioc (0 : ℝ) t.val,V ω (scalarTimeClamp d.T hT.le s))
  have hVt : MemLp Vt 2 μ := hV₂ t
  obtain ⟨hQ,hBudget⟩ := varianceClock_factor_weightedOccupation_second_moment hT μ ℱ V hVa hV₀ hV₄ hFourth t
  change MemLp Q 2 μ at hQ
  change Real.sqrt (∫ ω,(Q ω)^2 ∂μ) ≤ t.val*v₄^2 at hBudget
  let U := K • Vt+(L*C) • Q
  have hU : MemLp U 2 μ := (hVt.const_mul K).add (hQ.const_mul (L*C))
  have hEq (ω : Ω) : W ω = U ω := by dsimp only [W,U,Vt,Q,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  simp_rw [hEq]
  rw [← lpNorm_two_eq_sqrt_integral_sq hU.aestronglyMeasurable]
  refine (lpNorm_add_le (hVt.const_mul K) (g := (L*C) • Q) (by norm_num)).trans ?_
  have hScale (c : ℝ) (hc : 0 ≤ c) (f : Ω → ℝ) : lpNorm (c • f) 2 μ = c*lpNorm f 2 μ := by
    simpa only [coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hc] using (lpNorm_const_smul (p := 2) c f μ)
  change lpNorm (K • Vt) 2 μ+lpNorm ((L*C) • Q) 2 μ ≤ _
  rw [hScale _ hK,hScale _ (mul_nonneg hL hC),
    lpNorm_two_eq_sqrt_integral_sq hVt.aestronglyMeasurable,lpNorm_two_eq_sqrt_integral_sq hQ.aestronglyMeasurable]
  calc
    _ ≤ K*v₂+(L*C)*(t.val*v₄^2) := add_le_add (mul_le_mul_of_nonneg_left (hSecond t) hK)
      (mul_le_mul_of_nonneg_left hBudget (mul_nonneg hL hC))
    _ ≤ _ := (add_le_add (le_refl (K*v₂)) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right t.2.2 (sq_nonneg _)) (mul_nonneg hL hC))).trans_eq (by ring)

/-- Squaring a fourth-norm estimate yields the square root of the raw
fourth moment needed in the expected Taylor remainder. -/
theorem sqrt_integral_fourth_le_of_lpNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Ω → ℝ} (hD : MemLp D 4 μ) {K : ℝ} (hBound : lpNorm D 4 μ ≤ K) :
    Integrable (fun ω => (D ω)^4) μ ∧ Real.sqrt (∫ ω,(D ω)^4 ∂μ) ≤ K^2 := by
  have hAbs (x : ℝ) : |x|^(4 : ℕ) = x^4 := by rw [show (4 : ℕ) = 2*2 from rfl,pow_mul,pow_mul,sq_abs]
  have hAbs' (x : ℝ) : |x|^(4 : ℝ) = x^4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl,Real.rpow_natCast,hAbs]
  have hI : Integrable (fun ω => (D ω)^4) μ := by
    simpa only [Real.norm_eq_abs,hAbs] using hD.integrable_norm_pow (p := 4) (by norm_num)
  have hEq : lpNorm D 4 μ = Real.sqrt (Real.sqrt (∫ ω,(D ω)^4 ∂μ)) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hD.aestronglyMeasurable]
    simp only [Real.norm_eq_abs,ENNReal.toReal_ofNat,hAbs']
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (integral_nonneg (fun _ => by positivity))]
    norm_num
  rw [hEq] at hBound
  refine ⟨hI,?_⟩
  simpa only [Real.sq_sqrt (Real.sqrt_nonneg _)] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hBound 2

/-- A fourth-moment path budget also controls the first occupation
increment, by the probability-space embedding into L². -/
theorem abs_varianceClockOccupation_sub_le_of_path_lpNorm_four
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V X Z D : Ω → ℝ} (hV : MemLp V 2 μ) (hX : Measurable X) (hZ : Measurable Z)
    (hD : MemLp D 4 μ) (hDiff : ∀ᵐ ω ∂μ, ‖X ω-Z ω‖ ≤ D ω)
    {w : ℝ → ℝ} {B L : ℝ} (hL : 0 ≤ L) (hw : Measurable w)
    (hBound : ∀ z, |w z| ≤ B) (hLip : ∀ x z, |w x-w z| ≤ L*|x-z|) :
    |varianceClockOccupation μ V X w-varianceClockOccupation μ V Z w| ≤
      L*Real.sqrt (∫ ω,(V ω)^2 ∂μ)*lpNorm D 4 μ := by
  have hD₂ := hD.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hDm : AEStronglyMeasurable (fun ω => X ω-Z ω) μ := (hX.sub hZ).aestronglyMeasurable
  have hDiff₂ : MemLp (fun ω => X ω-Z ω) 2 μ := hD₂.mono' hDm hDiff
  have hPath : lpNorm (fun ω => X ω-Z ω) 2 μ ≤ lpNorm D 4 μ := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact (ENNReal.toReal_le_toReal hDiff₂.eLpNorm_ne_top hD.eLpNorm_ne_top).mpr
      ((eLpNorm_mono_ae_real hDm hDiff).trans (eLpNorm_le_eLpNorm_of_exponent_le
        (by norm_num : (2 : ℝ≥0∞) ≤ 4)))
  rw [lpNorm_two_eq_sqrt_integral_sq hDm] at hPath
  exact (abs_varianceClockOccupation_sub_le (hV.integrable (by norm_num)) hV hX.aemeasurable hZ.aemeasurable
    hDiff₂ hw hBound hLip).trans (mul_le_mul_of_nonneg_left hPath (mul_nonneg hL (Real.sqrt_nonneg _)))

/-- The common-driver Lamperti coupling controls the fourth path-difference
moment by the fourth power of the uniform height increment. -/
theorem varianceClock_heightCoupling_fourth_residual_budget
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (u v : C(Icc (0 : ℝ) d.T, ℝ)) (V : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t)) (hV₀ : ∀ ω t, 0 ≤ V ω t)
    {v₂ v₄ : ℝ} (hv₄ : 0 ≤ v₄)
    (hV₂ : ∀ t, Integrable (fun ω => (V ω t)^2) μ)
    (hMoment₂ : ∀ t, (∫ ω, (V ω t)^2 ∂μ) ≤ v₂^2)
    (hV₄ : ∀ t, Integrable (fun ω => (V ω t)^4) μ)
    (hMoment₄ : ∀ t, (∫ ω, (V ω t)^4 ∂μ) ≤ v₄^4)
    (J K X Z : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hJm : Measurable J) (hKm : Measurable K)
    (hXm : Measurable X) (hZm : Measurable Z)
    (hJM : Martingale (fun t ω => J ω t) ℱ μ) (hKM : Martingale (fun t ω => K ω t) ℱ μ)
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))) (fun t ω => J ω t))
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => v t*Real.sqrt (V ω t))) (fun t ω => K ω t))
    {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z) (hCa' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    {upper bound : ℝ} (hu : 0 ≤ upper) (hb : 0 ≤ bound)
    (hRange : ∀ s, 0 ≤ u s ∧ u s ≤ upper ∧ 0 ≤ v s ∧ v s ≤ upper)
    (hBound : ∀ z, |a z| ≤ bound) (z₀ : Ω → ℝ)
    (hEqX : ∀ ω t, X ω t = z₀ ω+J ω t-∫ s in (0 : ℝ)..(t : ℝ),
      (u (scalarTimeClamp d.T hT.le s))^2 * V ω (scalarTimeClamp d.T hT.le s) *
        a (X ω (scalarTimeClamp d.T hT.le s)))
    (hEqZ : ∀ ω t, Z ω t = z₀ ω+K ω t-∫ s in (0 : ℝ)..(t : ℝ),
      (v (scalarTimeClamp d.T hT.le s))^2 * V ω (scalarTimeClamp d.T hT.le s) *
        a (Z ω (scalarTimeClamp d.T hT.le s))) :
    let D := fun ω => ‖Z ω-X ω‖
    let N := 2*(Real.sqrt (Real.sqrt (576*v₂^2))+2*upper*bound*v₄*Real.sqrt d.T)
    MemLp D 4 μ ∧ lpNorm D 4 μ ≤ N*Real.sqrt d.T*‖v-u‖ ∧
      Integrable (fun ω => (D ω)^4) μ ∧
      Real.sqrt (∫ ω,(D ω)^4 ∂μ) ≤ N^2*d.T*‖v-u‖^2 := by
  intro D N
  let cl := scalarTimeClamp d.T hT.le
  let E := ∫ s in Ioc (0 : ℝ) d.T,(u (cl s)-v (cl s))^2
  obtain ⟨hMem,hNorm⟩ := varianceClock_transformed_coupling_L4 hT μ ℱ hc W hW hWsq hW₂ u v V
    hVa hV₀ hv₄ hV₂ hMoment₂ hV₄ hMoment₄ J K X Z hJm hKm hXm hZm hJM hKM hJ hK hDa hCa' hSign
    (ContinuousMap.id ℝ) (hPlus := 1) (by norm_num) hu hb (by intro x y; simp) hRange hBound z₀ hEqX hEqZ
  have hEqD (ω : Ω) : ‖(ContinuousMap.id ℝ).comp (X ω)-(ContinuousMap.id ℝ).comp (Z ω)‖ = D ω := by
    rw [ContinuousMap.id_comp,ContinuousMap.id_comp,norm_sub_rev]
  simp only [hEqD] at hMem hNorm
  have hBoundN : lpNorm D 4 μ ≤ N*Real.sqrt E := by simpa only [N,E,cl,mul_one] using hNorm
  obtain ⟨hI,hB⟩ := sqrt_integral_fourth_le_of_lpNorm_le hMem hBoundN
  have hE₀ : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  have hEnergy : E ≤ d.T*‖v-u‖^2 := by
    let ν := volume.restrict (Ioc (0 : ℝ) d.T)
    let F := fun s => (u (cl s)-v (cl s))^2
    have hF : Integrable F ν :=
      (((u.continuous.comp cl.continuous).sub (v.continuous.comp cl.continuous)).pow 2 |>.intervalIntegrable 0 d.T).1
    let _ : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Ioc]⟩
    have hComp : (∫ s,F s ∂ν) ≤ ∫ _ : ℝ, ‖v-u‖^2 ∂ν := by
      refine integral_mono hF (integrable_const _) (fun s => ?_)
      have h := (u-v).norm_coe_le_norm (cl s)
      simp only [ContinuousMap.sub_apply,Real.norm_eq_abs,norm_sub_rev u v] at h
      have hSq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs] at hSq
    simpa [E,F,ν,measureReal_def,Real.volume_Ioc,hT.le] using hComp
  refine ⟨hMem,hBoundN.trans ?_,hI,hB.trans ?_⟩
  · have h := Real.sqrt_le_sqrt hEnergy
    rw [Real.sqrt_mul hT.le,Real.sqrt_sq (norm_nonneg _)] at h
    exact (mul_le_mul_of_nonneg_left h (by dsimp only [N]; positivity)).trans_eq (by ring)
  · rw [mul_pow,Real.sq_sqrt hE₀]
    exact (mul_le_mul_of_nonneg_left hEnergy (sq_nonneg _)).trans_eq (by ring)

end DufetelleMath.MathematicalFinance
