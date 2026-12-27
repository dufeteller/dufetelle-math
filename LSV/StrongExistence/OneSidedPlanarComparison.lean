/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarMaximumExpectedIto
import LSV.StrongExistence.Proposition157Energy

/-! Quadratic comparison with a one-sided drift estimate, as used in Proposition 15.1. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace LSV

/-- The expected quadratic identity keeps the drift paired with the signed state. -/
theorem BoundedScalarItoData.expected_square
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (X : BoundedScalarItoData μ ℱ R L)
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    (∫ ξ, (X.state t ξ)^2 ∂μ) - (∫ ξ, (X.state s ξ)^2 ∂μ) =
      ∫ z : Ω × ℝ, 2 * X.state (scalarTimeClamp T hT z.2) z.1 * X.drift z.2 z.1 +
        (X.diff z.2 z.1)^2 ∂μ.prod (volume.restrict (Ioc s.val t.val)) := by
  have hc : Martingale (fun u ξ => X.mart u ξ * X.mart u ξ -
      ∫ r in Ioc 0 u.val, X.diff r ξ * X.diff r ξ) ℱ μ := by
    simpa only [pow_two] using X.compensator
  have h := smoothScalarMaximum_expected_ito_bounded_pair hT μ ℱ R L hR hL X X hc
    s t hst 1 zero_lt_one (fun x => x^2) (contDiff_id.pow 2)
  dsimp only at h
  have hmax (x : ℝ) : smoothScalarMaximum 1 x x = x := by
    simp [smoothScalarMaximum,smoothAbsolute]
  simp only [hmax] at h
  rw [h]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  have d₁ : deriv (fun x : ℝ => x^2) = fun x => 2*x := by
    funext x
    simp
  have d₂ : deriv (fun x : ℝ => 2*x) = fun _ => 2 := by
    funext x
    simp
  rw [show deriv (deriv (fun x : ℝ => x^2)) = (fun _ => 2) by rw [d₁,d₂],d₁]
  ring

/-- If the sum of the signed quadratic generators is bounded by an integrable
multiple of the squared distance, both stopped coordinate differences vanish. -/
theorem bounded_planar_difference_zero
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (X Y : BoundedScalarItoData μ ℱ R L)
    (k : ℝ → ℝ) (hk : IntegrableOn k (Ioc 0 T))
    (h₀ : ∀ᵐ ξ ∂μ, X.state ⟨0, le_rfl, hT⟩ ξ = 0 ∧ Y.state ⟨0, le_rfl, hT⟩ ξ = 0)
    (hgen : ∀ᵐ z ∂μ.prod (volume.restrict (Ioc 0 T)),
      (2 * X.state (scalarTimeClamp T hT z.2) z.1 * X.drift z.2 z.1 + (X.diff z.2 z.1)^2) +
      (2 * Y.state (scalarTimeClamp T hT z.2) z.1 * Y.drift z.2 z.1 + (Y.diff z.2 z.1)^2) ≤
      k z.2 * ((X.state (scalarTimeClamp T hT z.2) z.1)^2 +
        (Y.state (scalarTimeClamp T hT z.2) z.1)^2)) :
    ∀ᵐ ξ ∂μ, ∀ t, X.state t ξ = 0 ∧ Y.state t ξ = 0 := by
  let ν := volume.restrict (Ioc 0 T)
  let c := scalarTimeClamp T hT
  let A (P : BoundedScalarItoData μ ℱ R L) (z : Ω × ℝ) :=
    2 * P.state (c z.2) z.1 * P.drift z.2 z.1 + (P.diff z.2 z.1)^2
  let G (z : Ω × ℝ) := A X z + A Y z
  let E (r : ℝ) := ∫ ξ, (X.state (c r) ξ)^2 + (Y.state (c r) ξ)^2 ∂μ
  let H (r : ℝ) := ∫ s in 0..r, ∫ ξ, G (ξ,s) ∂μ
  have hc (t : Icc (0 : ℝ) T) : c t.val = t := by
    exact Subtype.ext (scalarTimeClamp_value T hT t.val t.2)
  have hA (P : BoundedScalarItoData μ ℱ R L) : Integrable (A P) (μ.prod ν) := by
    have hm : Measurable (fun z : Ω × ℝ => 2 * P.state (c z.2) z.1) :=
      measurable_const.mul (P.measurable_state.comp
        ((c.continuous.measurable.comp measurable_snd).prodMk measurable_fst))
    refine (P.integrable_drift.bdd_mul hm.aestronglyMeasurable (?_ : ∀ᵐ z ∂μ.prod ν,
      ‖2 * P.state (c z.2) z.1‖ ≤ 2*R)).add P.square_diff.integrable_sq
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae P.bound] with z hz
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_mul_of_nonneg_left (hz (c z.2)).1 (by norm_num)
  have hG : Integrable G (μ.prod ν) := (hA X).add (hA Y)
  have hGtime : IntervalIntegrable (fun r => ∫ ξ, G (ξ,r) ∂μ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hG.integral_prod_right
  have hSq (P : BoundedScalarItoData μ ℱ R L) (t : Icc (0 : ℝ) T) :
      Integrable (fun ξ => (P.state t ξ)^2) μ := by
    apply MemLp.integrable_sq (h := ?_)
    apply MemLp.of_bound ((P.adapted t).mono (ℱ.le t)).aestronglyMeasurable R
    exact P.bound.mono (fun ξ hb => by simpa [Real.norm_eq_abs] using (hb t).1)
  have hE (r : ℝ) (hr : r ∈ Icc 0 T) : E r = H r := by
    let s : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
    let t : Icc (0 : ℝ) T := ⟨r,hr⟩
    have hu : s ≤ t := hr.1
    have hX := X.expected_square hT hR hL s t hu
    have hY := Y.expected_square hT hR hL s t hu
    have hX₀ : (∫ ξ, (X.state s ξ)^2 ∂μ) = 0 := by
      rw [← integral_zero Ω ℝ]
      apply integral_congr_ae
      exact h₀.mono (fun ξ hξ => by simp only [s, hξ.1, zero_pow (by decide : 2 ≠ 0)])
    have hY₀ : (∫ ξ, (Y.state s ξ)^2 ∂μ) = 0 := by
      rw [← integral_zero Ω ℝ]
      apply integral_congr_ae
      exact h₀.mono (fun ξ hξ => by simp only [s, hξ.2, zero_pow (by decide : 2 ≠ 0)])
    change _ - _ = ∫ z, A X z ∂μ.prod (volume.restrict (Ioc 0 r)) at hX
    change _ - _ = ∫ z, A Y z ∂μ.prod (volume.restrict (Ioc 0 r)) at hY
    have hμ : μ.prod (volume.restrict (Ioc 0 r)) ≤ μ.prod ν :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioc_subset_Ioc_right hr.2) le_rfl)
    dsimp only [H]
    rw [intervalIntegral.integral_of_le hr.1,← integral_prod_symm G (hG.mono_measure hμ)]
    change E r = ∫ z, A X z + A Y z ∂μ.prod (volume.restrict (Ioc 0 r))
    dsimp only [E]
    rw [show c r = t from hc t,integral_add (hSq X t) (hSq Y t),
      integral_add ((hA X).mono_measure hμ) ((hA Y).mono_measure hμ)]
    rw [hX₀,sub_zero] at hX
    rw [hY₀,sub_zero] at hY
    rw [hX,hY]
  have hD : ∀ᵐ r ∂ν, deriv H r ≤ k r * H r := by
    have ht : ∀ᵐ r ∂ν, ∀ᵐ ξ ∂μ,
        G (ξ,r) ≤ k r * ((X.state (c r) ξ)^2 + (Y.state (c r) ξ)^2) := by
      exact Measure.ae_ae_of_ae_prod
        (p := fun z : ℝ × Ω => G (z.2,z.1) ≤ k z.1 *
          ((X.state (c z.1) z.2)^2 + (Y.state (c z.1) z.2)^2))
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hgen)
    filter_upwards [ht, hG.swap.prod_right_ae, ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hGtime.ae_hasDerivAt_integral] with r hkG hi hr hd
    have hr' : r ∈ Icc 0 T := ⟨hr.1.le,hr.2⟩
    have hd' : HasDerivAt H (∫ ξ, G (ξ,r) ∂μ) r :=
      hd (by simpa only [uIcc_of_le hT] using hr') 0 left_mem_uIcc
    rw [hd'.deriv,← hE r hr']
    dsimp only [E]
    rw [← integral_const_mul]
    exact integral_mono_ae hi (((hSq X (c r)).add (hSq Y (c r))).const_mul (k r)) hkG
  have hzero := CommonMarginal.energy_zero_of_differential_bound hT H k
    (hGtime.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hk) (by simp [H])
    (fun r hr => (hE r hr) ▸ integral_nonneg (fun _ => by positivity)) hD
  have hpoint (t : Icc (0 : ℝ) T) : ∀ᵐ ξ ∂μ, X.state t ξ = 0 ∧ Y.state t ξ = 0 := by
    have he := (hE t.val t.2).trans (hzero t.val t.2)
    dsimp only [E] at he
    rw [hc] at he
    have hn : ∀ᵐ ξ ∂μ, 0 ≤ (X.state t ξ)^2 + (Y.state t ξ)^2 :=
      ae_of_all _ (fun _ => by positivity)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn
      ((hSq X t).add (hSq Y t))).1 he
    exact hz.mono (fun ξ hξ => by
      change (X.state t ξ)^2 + (Y.state t ξ)^2 = 0 at hξ
      constructor <;> nlinarith only [hξ,sq_nonneg (X.state t ξ),sq_nonneg (Y.state t ξ)])
  obtain ⟨S,hSc,hSd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  let : Countable S := hSc.to_subtype
  have hS : ∀ᵐ ξ ∂μ, ∀ t : S, X.state t.val ξ = 0 ∧ Y.state t.val ξ = 0 :=
    ae_all_iff.2 (fun t => hpoint t.val)
  filter_upwards [hS,X.continuous_state,Y.continuous_state] with ξ hξ hx hy t
  exact ⟨(show EqOn (X.state · ξ) 0 S from fun u hu => (hξ ⟨u,hu⟩).1).closure
      hx continuous_const (hSd t),
    (show EqOn (Y.state · ξ) 0 S from fun u hu => (hξ ⟨u,hu⟩).2).closure
      hy continuous_const (hSd t)⟩

end LSV
