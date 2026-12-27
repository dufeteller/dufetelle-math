/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicEntropyTestSeparation
import LSV.StrongExistence.EntropyWeakMultipliers

/-! Identification of a signed weak score by its product with the
strongly convergent root. At vanishing density the source vanishes, and
the dropped part of the diffusion quadratic form is nonnegative. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace LSV

/-- Weak convergence of a signed field can be tested against a moving
strongly convergent root times a bounded, fixed scalar test. -/
theorem weak_strong_L2_mul_test_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ℕ} (hl : l ≤ atTop)
    (u r : ℕ → X → ℝ) (U R ψ : X → ℝ)
    (hu : ∀ n, MemLp (u n) 2 μ) (hr : ∀ n, MemLp (r n) 2 μ)
    (hU : MemLp U 2 μ) (hR : MemLp R 2 μ)
    (hw : ∀ v : Lp ℝ 2 μ, Tendsto (fun n => ⟪(hu n).toLp (u n),v⟫_ℝ) l (𝓝 ⟪hU.toLp U,v⟫_ℝ))
    (hs : Tendsto (fun n => (hr n).toLp (r n)) atTop (𝓝 (hR.toLp R)))
    (C B : ℝ) (hb : ∀ᶠ n in l, ‖(hu n).toLp (u n)‖ ≤ C)
    (hψ : AEStronglyMeasurable ψ μ) (hB : ∀ᵐ w ∂μ, |ψ w| ≤ B) :
    Tendsto (fun n => ∫ w, (u n w*r n w)*ψ w ∂μ) l (𝓝 (∫ w, (U w*R w)*ψ w ∂μ)) := by
  have ht := tendsto_L2_mul_bounded_ae (fun _ => ψ) r ψ R (fun _ => hψ) hψ hr hR B
    (fun _ => hB) hB (ae_of_all _ (fun _ => tendsto_const_nhds)) hs
  let htop := memLp_top_of_bound hψ B (by simpa only [Real.norm_eq_abs] using hB)
  have he {f v : X → ℝ} (hf : MemLp f 2 μ) (hv : MemLp v 2 μ) :
      ⟪hf.toLp f,(htop.mul (r := 2) hv).toLp (fun w => ψ w*v w)⟫_ℝ =
        ∫ w, (f w*v w)*ψ w ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,(htop.mul (r := 2) hv).coeFn_toLp] with w hfw hvw
    change ((htop.mul (r := 2) hv).toLp (fun w => ψ w*v w)) w = ψ w*v w at hvw
    rw [hfw,hvw,Real.inner_apply]
    ring
  simpa only [he (hu _) (hr _),he hU hR] using weak_strong_inner_tendsto hw (ht.mono_left hl) hb

/-- Equality of numerator pairings implies equality of signed fields
where the common weight is nonzero. This uses all smooth periodic
space-time tests. -/
theorem entropy_signed_fields_agree_of_pairings (T Lx Ly : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (u v r : ℝ × (ℝ × ℝ) → ℝ)
    (hu : MemLp u 2 (activeRectMeasure T Lx Ly))
    (hv : MemLp v 2 (activeRectMeasure T Lx Ly))
    (hr : MemLp r 2 (activeRectMeasure T Lx Ly))
    (he : ∀ φ : periodicSpaceTimeTests Lx Ly,
      (∫ w, (u w*r w)*φ w ∂activeRectMeasure T Lx Ly) =
        ∫ w, (v w*r w)*φ w ∂activeRectMeasure T Lx Ly) :
    ∀ᵐ w ∂activeRectMeasure T Lx Ly, r w ≠ 0 → u w = v w := by
  let μ := activeRectMeasure T Lx Ly
  let F := fun w => u w*r w
  let G := fun w => v w*r w
  have hF : Integrable F μ := (hu.mul (r := 1) hr).integrable (by norm_num)
  have hG : Integrable G μ := (hv.mul (r := 1) hr).integrable (by norm_num)
  have hh := periodic_space_time_pairings_separate T Lx Ly hx hy (F-G) (hF.sub hG) (by
    intro φ
    have hu' := periodicTimeTest_product_integrable _ _ _ _ hF _ φ.property.1.continuous
    have hv' := periodicTimeTest_product_integrable _ _ _ _ hG _ φ.property.1.continuous
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub hu' hv']
    exact sub_eq_zero.mpr (he φ))
  filter_upwards [hh] with w hw hrw
  exact mul_right_cancel₀ hrw (sub_eq_zero.mp hw)

/-- Replacing a weak cluster field by a representative vanishing on
the common zero set can only decrease the full weighted production. -/
theorem entropy_projected_quadratic_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A B U V ρ ξ : X → ℝ) (s : Set X)
    (hρ : ∀ᵐ w ∂μ, |ρ w| ≤ 1) (hξ : ∀ᵐ w ∂μ, 0 ≤ ξ w)
    (he : ∀ᵐ w ∂μ, A w = s.indicator U w ∧ B w = s.indicator V w) :
    ∀ᵐ w ∂μ, ξ w*(A w^2+2*ρ w*A w*B w+B w^2) ≤ ξ w*(U w^2+2*ρ w*U w*V w+V w^2) := by
  filter_upwards [hρ,hξ,he] with w hρ hξ he
  rw [he.1,he.2]
  by_cases hs : w ∈ s
  · simp [hs]
  · simp only [Set.indicator_of_notMem hs,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,add_zero]
    have hn := pow_le_pow_left₀ (abs_nonneg _) hρ 2
    rw [sq_abs,one_pow] at hn
    apply mul_nonneg hξ
    nlinarith only [sq_nonneg (U w+ρ w*V w),mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg (V w))]

end LSV
