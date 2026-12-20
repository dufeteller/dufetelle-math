import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Essential bounds on the price bands give a global multiplier bound. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A common essential bound on the unit price bands is a global essential
bound, for any measure with a measurable real price coordinate. -/
theorem ae_le_of_uniform_price_bands {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {x : X → ℝ} (hx : Measurable x) {f : X → ℝ} {M : ℝ}
    (h : ∀ k : ℤ, ∀ᵐ z ∂μ.restrict (x ⁻¹' Ico (k : ℝ) ((k : ℝ)+1)), f z ≤ M) :
    ∀ᵐ z ∂μ, f z ≤ M := by
  have he : ∀ᵐ z ∂μ, ∀ k : ℤ, z ∈ x ⁻¹' Ico (k : ℝ) ((k : ℝ)+1) → f z ≤ M :=
    ae_all_iff.2 fun k => (ae_restrict_iff' (hx measurableSet_Ico)).mp (h k)
  have hc : ⋃ k : ℤ, Ico (k : ℝ) ((k : ℝ)+1) = univ := iUnion_Ico_intCast ℝ
  filter_upwards [he] with z hz
  have hm : x z ∈ ⋃ k : ℤ, Ico (k : ℝ) ((k : ℝ)+1) := hc.symm ▸ mem_univ (x z)
  obtain ⟨k,hk⟩ := mem_iUnion.mp hm
  exact hz k hk

/-- The global coefficient class inherits the same bound as its local
price-band representatives. -/
theorem memLp_top_of_uniform_price_bands {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {x : X → ℝ} (hx : Measurable x) {f : X → E} {M : ℝ}
    (hf : AEStronglyMeasurable f μ)
    (h : ∀ k : ℤ, ∀ᵐ z ∂μ.restrict (x ⁻¹' Ico (k : ℝ) ((k : ℝ)+1)), ‖f z‖ ≤ M) :
    MemLp f ⊤ μ :=
  memLp_top_of_bound hf M (ae_le_of_uniform_price_bands hx h)

/-- A subunit local bound on two relative moments keeps both physical
denominators positive almost everywhere on the whole price domain. -/
theorem ae_positive_relative_moments_of_uniform_price_bands {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {x : X → ℝ} (hx : Measurable x) {u v : X → ℝ} {r : ℝ} (hr : r < 1)
    (hu : ∀ k : ℤ, ∀ᵐ z ∂μ.restrict (x ⁻¹' Ico (k : ℝ) ((k : ℝ)+1)), |u z| ≤ r)
    (hv : ∀ k : ℤ, ∀ᵐ z ∂μ.restrict (x ⁻¹' Ico (k : ℝ) ((k : ℝ)+1)), |v z| ≤ r) :
    ∀ᵐ z ∂μ, 1-r ≤ 1+u z ∧ 1-r ≤ 1+v z ∧ 0 < (1+u z)/(1+v z) := by
  filter_upwards [ae_le_of_uniform_price_bands hx hu,ae_le_of_uniform_price_bands hx hv] with z hu' hv'
  have hu₀ : 1-r ≤ 1+u z := by linarith only [(neg_le_abs (u z)).trans hu']
  have hv₀ : 1-r ≤ 1+v z := by linarith only [(neg_le_abs (v z)).trans hv']
  have hpos := sub_pos.mpr hr
  exact ⟨hu₀,hv₀,div_pos (hpos.trans_le hu₀) (hpos.trans_le hv₀)⟩

end DufetelleMath.Analysis
