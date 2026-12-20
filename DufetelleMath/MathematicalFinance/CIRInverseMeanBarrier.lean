import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! A sharp barrier for the CIR inverse first moment. -/

open Filter MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- An absolutely continuous curve with nonpositive derivative above a
level stays below that level if it starts there or below. -/
theorem le_level_of_integral_slope_nonpos_above {T M : ℝ} (hT : 0 ≤ T)
    {f f' : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) (h₀ : f 0 ≤ M)
    (hFTC : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      f t-f s = ∫ r in s..t, f' r)
    (hNeg : ∀ᵐ r ∂volume.restrict (Ioc 0 T), M < f r → f' r ≤ 0) :
    ∀ t ∈ Icc 0 T, f t ≤ M := by
  intro t ht
  by_contra! hNot
  let E := Icc 0 t ∩ f ⁻¹' Iic M
  have hClosed : IsClosed E := (hf.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Iic
  have hCompact : IsCompact E := isCompact_Icc.of_isClosed_subset hClosed inter_subset_left
  have hNonempty : E.Nonempty := ⟨0,⟨⟨le_rfl,ht.1⟩,h₀⟩⟩
  let s := sSup E
  have hs : s ∈ E := hCompact.sSup_mem hNonempty
  have hsT : s ∈ Icc 0 T := ⟨hs.1.1,hs.1.2.trans ht.2⟩
  have hsM : f s ≤ M := hs.2
  have hNo (r : ℝ) (hr : r ∈ Ioc s t) : M < f r := by
    by_contra! hrM
    have hrE : r ∈ E := ⟨⟨hs.1.1.trans hr.1.le,hr.2⟩,hrM⟩
    exact (not_le_of_gt hr.1) (le_csSup hCompact.bddAbove hrE)
  have hν : volume.restrict (Ioc s t) ≤ volume.restrict (Ioc 0 T) :=
    Measure.restrict_mono (Ioc_subset_Ioc hsT.1 ht.2) le_rfl
  have hNegOn : ∀ᵐ r ∂volume.restrict (Ioc s t), f' r ≤ 0 := by
    filter_upwards [ae_mono hν hNeg,ae_restrict_mem measurableSet_Ioc] with r hr hrt
    exact hr (hNo r hrt)
  have hInt : (∫ r in s..t, f' r) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hs.1.2]
    exact integral_nonpos_of_ae hNegOn
  have h := hFTC s hsT t ht hs.1.2
  linarith

end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance

/-- Jensen transforms the inverse-second-moment drift bound into the
closed scalar differential inequality for the inverse first moment. -/
theorem cir_inverseMean_drift_le_quadratic
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hInv : Integrable (fun w => (Y w)⁻¹) μ)
    (hInv₂ : Integrable (fun w => ((Y w)⁻¹)^2) μ)
    {κ b : ℝ} (hb : 0 ≤ b) :
    κ*(∫ w, (Y w)⁻¹ ∂μ)-b*(∫ w, ((Y w)⁻¹)^2 ∂μ) ≤
      κ*(∫ w, (Y w)⁻¹ ∂μ)-b*(∫ w, (Y w)⁻¹ ∂μ)^2 := by
  have hSq : (∫ w, (Y w)⁻¹ ∂μ)^2 ≤ ∫ w, ((Y w)⁻¹)^2 ∂μ :=
    (show ConvexOn ℝ univ (fun x : ℝ => x^2) from (by decide : Even (2 : ℕ)).convexOn_pow).map_integral_le
      (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _) hInv hInv₂
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hSq hb) _

/-- The published inverse first moment remains below 50 from the initial
value 25 under the absolutely continuous CIR inverse-moment equation. -/
theorem heston_inverseMean_le_fifty {T : ℝ} (hT : 0 ≤ T)
    {m d : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 T)) (h₀ : m 0 = 25)
    (hFTC : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → m t-m s = ∫ r in s..t, d r)
    (hDrift : ∀ᵐ r ∂volume.restrict (Ioc 0 T), d r ≤ 2*m r-(1/25)*m r^2) :
    ∀ t ∈ Icc 0 T, m t ≤ 50 := by
  refine DufetelleMath.Analysis.le_level_of_integral_slope_nonpos_above hT hm (by rw [h₀]; norm_num)
    hFTC ?_
  filter_upwards [hDrift] with r hr hAbove
  have hPoly : 2*m r-(1/25)*m r^2 ≤ 0 := by
    nlinarith only [mul_nonneg (show 0 ≤ m r by linarith) (show 0 ≤ m r-50 by linarith)]
  exact hr.trans hPoly

end DufetelleMath.MathematicalFinance
