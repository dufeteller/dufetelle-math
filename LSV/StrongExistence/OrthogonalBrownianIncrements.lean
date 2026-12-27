/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.LinearProjectionIndependence
import LSV.Probability.LevyCharacterization

/-! Joint increment independence for an orthogonal pair of unit-clock conductors. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

/-- Orthogonal unit-clock conductors have vector increments with product
Gaussian law independent of the entire past. Apply scalar Lévy to normalized
linear combinations and then use uniqueness of characteristic functions. -/
theorem orthogonal_unit_clock_vector_increment
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : Martingale B ℱ μ) (hU : Martingale U ℱ μ)
    (hBc : ∀ ω, Continuous (B · ω)) (hUc : ∀ ω, Continuous (U · ω))
    (hB0 : B ⊥ =ᵐ[μ] 0) (hU0 : U ⊥ =ᵐ[μ] 0)
    (hBQ : Martingale (fun t ω => (B t ω)^2 - t.val) ℱ μ)
    (hUQ : Martingale (fun t ω => (U t ω)^2 - t.val) ℱ μ)
    (hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ)
    (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t) :
    let X := fun ω => (B t ω - B s ω, U t ω - U s ω)
    let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
    Indep (ℱ s) (MeasurableSpace.comap X inferInstance) μ ∧
      HasLaw X ((gaussianReal 0 v).prod (gaussianReal 0 v)) μ := by
  intro X v
  have hBm u : Measurable (B u) := ((hB.stronglyAdapted u).mono (ℱ.le _)).measurable
  have hUm u : Measurable (U u) := ((hU.stronglyAdapted u).mono (ℱ.le _)).measurable
  have hXm : Measurable X := (((hBm t).sub (hBm s)).prodMk ((hUm t).sub (hUm s)))
  have hproj (L : StrongDual ℝ (ℝ × ℝ)) :
      Indep (ℱ s) (MeasurableSpace.comap (L ∘ X) inferInstance) μ ∧
        HasLaw (L ∘ X) (gaussianReal 0 (NNReal.mk ((L (1, 0))^2 + (L (0, 1))^2) (by positivity) * v)) μ := by
    let a := L (1, 0)
    let b := L (0, 1)
    have hL (x y : ℝ) : L (x, y) = a * x + b * y := by
      have he : (x,y) = x • (1,0) + y • (0,1) := by ext <;> simp
      calc
        L (x, y) = L (x • (1, 0) + y • (0, 1)) := congrArg L he
        _ = _ := by
          rw [map_add, map_smul, map_smul]
          simp only [smul_eq_mul, a, b]
          ring
    let c := Real.sqrt (a^2 + b^2)
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hc2 : c^2 = a^2 + b^2 := Real.sq_sqrt (by positivity)
    by_cases hc : c = 0
    · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have he : L ∘ (fun ω => (B t ω - B s ω, U t ω - U s ω)) = fun _ => 0 := by
        funext ω
        simp [hL, ha, hb]
      constructor
      · rw [he, MeasurableSpace.comap_const]
        exact indep_bot_right _
      · rw [he, show L (1, 0) = 0 from ha, show L (0, 1) = 0 from hb]
        have hzero : HasLaw (fun _ : Ω => (0 : ℝ)) (Measure.dirac 0) μ :=
          hasLaw_dirac_of_ae_eq (Filter.EventuallyEq.rfl)
        have hh : NNReal.mk ((0 : ℝ)^2 + (0 : ℝ)^2) (by positivity) = 0 :=
          NNReal.eq (by norm_num)
        rw [hh, zero_mul, gaussianReal_zero_var]
        exact hzero
    · let α := a / c
      let β := b / c
      have hαβ : α^2 + β^2 = 1 := by
        dsimp [α, β]
        rw [div_pow, div_pow, ← add_div, ← hc2, div_self (pow_ne_zero _ hc)]
      let M : Icc (0 : ℝ) d.T → Ω → ℝ := fun u ω => α * B u ω + β * U u ω
      have hM : Martingale M ℱ μ := (hB.smul α).add (hU.smul β)
      have hMc (ω) : Continuous (M · ω) := ((hBc ω).const_mul α).add ((hUc ω).const_mul β)
      have hM0 : M ⊥ =ᵐ[μ] 0 := by
        filter_upwards [hB0, hU0] with ω hb hu
        simp [M, show B ⊥ ω = 0 from hb, show U ⊥ ω = 0 from hu]
      have hMQ : Martingale (fun u ω => (M u ω)^2 - u.val) ℱ μ := by
        convert ((hBQ.smul (α^2)).add (hUQ.smul (β^2))).add (hBU.smul (2 * α * β)) using 1
        funext u ω
        change (α * B u ω + β * U u ω)^2 - u.val =
          α^2 * ((B u ω)^2 - u.val) + β^2 * ((U u ω)^2 - u.val) +
            (2 * α * β) * (B u ω * U u ω)
        linear_combination u.val * hαβ
      have hBM := d.finiteHorizonBrownian_of_continuous_unit_clock hT μ ℱ M hM hMc hM0 hMQ
      have hm := hBM.increment_indep s t hst
      have he : L ∘ (fun ω => (B t ω - B s ω, U t ω - U s ω)) =
          (fun z : ℝ => c * z) ∘ (fun ω => M t ω - M s ω) := by
        funext ω
        simp only [Function.comp_apply, hL, M, α, β]
        field_simp
        ring
      rw [he]
      constructor
      · apply (Indep_iff _ _ μ).2
        intro x y hx hy
        apply (Indep_iff _ _ μ).1 hm x y hx
        exact (MeasurableSpace.comap_le_comap_of_eq_comp (g := fun ω =>
          c * (M t ω - M s ω)) (f := fun ω => M t ω - M s ω)
          (fun z : ℝ => c * z) (measurable_const.mul measurable_id) rfl) y hy
      · have hv : NNReal.mk (c^2) (sq_nonneg c) = NNReal.mk (a^2 + b^2) (by positivity) :=
          NNReal.eq hc2
        change HasLaw (fun ω => c * (M t ω - M s ω))
          (gaussianReal 0 (NNReal.mk (a^2 + b^2) (by positivity) * v)) μ
        rw [← hv]
        simpa only [mul_zero] using gaussianReal_const_mul (hBM.increment_law s t hst) c
  refine ⟨indep_of_all_linear_projections (ℱ s) μ X hXm (fun L => (hproj L).1),
    hXm.aemeasurable, ?_⟩
  let : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2
    inferInstance
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_prod, charFunDual_eq_charFun_map_one L,
    Measure.map_map L.continuous.measurable hXm, (hproj L).2.map_eq]
  have hleft : (L.comp (.inl ℝ ℝ ℝ)) = L (1, 0) • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    change L (x, 0) = L (1, 0) * x
    rw [show (x, (0 : ℝ)) = x • (1, 0) by ext <;> simp, map_smul]
    exact mul_comm _ _
  have hright : (L.comp (.inr ℝ ℝ ℝ)) = L (0, 1) • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    change L (0, x) = L (0, 1) * x
    rw [show ((0 : ℝ), x) = x • (0, 1) by ext <;> simp, map_smul]
    exact mul_comm _ _
  rw [hleft, hright, charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  change charFun (gaussianReal 0 _) 1 =
    charFun ((gaussianReal 0 v).map (fun x => L (1, 0) * x)) 1 *
      charFun ((gaussianReal 0 v).map (fun x => L (0, 1) * x)) 1
  rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  simp only [mul_zero, charFun_gaussianReal]
  rw [← Complex.exp_add]
  congr 1
  simp only [NNReal.coe_mul, NNReal.coe_mk]
  push_cast
  ring

end LSV.OriginalLSVCoefficientValues
