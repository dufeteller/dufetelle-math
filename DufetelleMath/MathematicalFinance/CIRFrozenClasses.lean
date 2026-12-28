/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalDivergenceValues
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Bounded frozen coefficients, their current increment and the two
covariance divergences on the light graph. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

local notation "BC" => BoundedContinuousFunction ℝ ℝ

private noncomputable def frozenPriceProfile (f : ℝ → ℝ) (hf : Continuous f)
    {M : ℝ} (hb : ∀ x, |f x| ≤ M) : BC :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf M
    (fun x => (Real.norm_eq_abs _).trans_le (hb x))

private theorem exists_frozenPriceClass (μ : Measure (ℝ × ℝ)) (f : BC) :
    ∃ c : Lp ℝ ⊤ μ, ∀ᵐ z ∂μ, c z = f z.1 := by
  have hm : MemLp (fun z : ℝ × ℝ => f z.1) ⊤ μ :=
    memLp_top_of_bound (f.continuous.comp continuous_fst).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun z => f.norm_coe_le_norm z.1)
  exact ⟨_,hm.coeFn_toLp⟩

private theorem frozenHalfValue (q c : ℝ → ℝ) (x : ℝ) :
    (1/2 : ℝ) * (deriv c x + c x * q x) =
      deriv (fun y => c y / 2) x + c x / 2 * q x := by
  rw [deriv_div_const]
  ring

private theorem frozenProductValue (q c p : ℝ → ℝ)
    (hc : ContDiff ℝ 1 c) (hp : ContDiff ℝ 1 p) (x : ℝ) :
    c x * deriv p x + (deriv c x + c x * q x) * p x =
      deriv (c * p) x + (c x * p x) * q x := by
  rw [deriv_mul (hc.differentiable (by simp) x) (hp.differentiable (by simp) x)]
  ring

variable {ν rate : ℝ} (j : ℝ)
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "B" => (Lp ℝ ⊤ μ : Type)

/-- The order-zero value and first price derivative of the two relative
profiles suffice to define all five frozen classes. The covariance terms
come from the increment product and the half covariance of the rank term. -/
theorem exists_cirFrozenClasses (a₀ : ℝ) (q c₀ w p : ℝ → ℝ) (a b c : B)
    (ha : ∀ᵐ z ∂μ, a z = a₀) (hb : ∀ᵐ z ∂μ, b z = a₀/2 * (1 + q z.1))
    (hc : ∀ᵐ z ∂μ, c z = c₀ z.1) (hq : Continuous q) (hc₀ : ContDiff ℝ 1 c₀)
    (hw : ContDiff ℝ 1 w) (hp : ContDiff ℝ 1 p) {M : ℝ}
    (hB : ∀ x, |q x| ≤ M ∧ |c₀ x| ≤ M ∧ |deriv c₀ x| ≤ M ∧
      |w x| ≤ M ∧ |deriv w x| ≤ M ∧ |p x| ≤ M ∧ |deriv p x| ≤ M) :
    ∃ a' b' c' E D : B,
      IsCIRCurrentIncrement (ν := ν) (rate := rate) j a₀ q c₀
        (fun x => deriv c₀ x + c₀ x * q x) w (deriv w) p (deriv p) (a'-a) (b'-b) (c'-c) E ∧
      (∀ᵐ z ∂μ, D z = deriv (fun x => c₀ x / 2) z.1 + c₀ z.1 / 2 * q z.1) ∧
      (∀ᵐ z ∂μ, E z = deriv (c₀ * p) z.1 + (c₀ z.1 * p z.1) * q z.1) ∧
      (∀ᵐ z ∂μ, D z = (1/2 : ℝ) * (deriv c₀ z.1 + c₀ z.1 * q z.1)) ∧
      (∀ᵐ z ∂μ, a' z = a z * (1 + w z.1)) ∧
      (∀ᵐ z ∂μ, b' z = b z * (1 + w z.1) + a z / 2 * deriv w z.1) ∧
      (∀ᵐ z ∂μ, c' z = c z * (1 + p z.1)) := by
  let Q := frozenPriceProfile q hq (fun x => (hB x).1)
  let C := frozenPriceProfile c₀ hc₀.continuous (fun x => (hB x).2.1)
  let Cx := frozenPriceProfile (deriv c₀) hc₀.continuous_deriv_one (fun x => (hB x).2.2.1)
  let W := frozenPriceProfile w hw.continuous (fun x => (hB x).2.2.2.1)
  let Wx := frozenPriceProfile (deriv w) hw.continuous_deriv_one (fun x => (hB x).2.2.2.2.1)
  let P := frozenPriceProfile p hp.continuous (fun x => (hB x).2.2.2.2.2.1)
  let Px := frozenPriceProfile (deriv p) hp.continuous_deriv_one (fun x => (hB x).2.2.2.2.2.2)
  let K : ℝ → BC := BoundedContinuousFunction.const ℝ
  obtain ⟨a',hA⟩ := exists_frozenPriceClass μ (K a₀ * (1 + W))
  obtain ⟨b',hB'⟩ := exists_frozenPriceClass μ (K (a₀/2) * (1 + Q) * (1 + W) + K (a₀/2) * Wx)
  obtain ⟨c',hC⟩ := exists_frozenPriceClass μ (C * (1 + P))
  obtain ⟨E,hE⟩ := exists_frozenPriceClass μ (C * Px + (Cx + C * Q) * P)
  obtain ⟨D,hD⟩ := exists_frozenPriceClass μ (K (1/2) * (Cx + C * Q))
  have ea : ∀ᵐ z ∂μ, a' z = a₀ * (1 + w z.1) := hA
  have eb : ∀ᵐ z ∂μ, b' z = a₀/2 * (1 + q z.1) * (1 + w z.1) + a₀/2 * deriv w z.1 := hB'
  have ec : ∀ᵐ z ∂μ, c' z = c₀ z.1 * (1 + p z.1) := hC
  have ee : ∀ᵐ z ∂μ, E z = c₀ z.1 * deriv p z.1 +
      (deriv c₀ z.1 + c₀ z.1 * q z.1) * p z.1 := hE
  have ed : ∀ᵐ z ∂μ, D z = (1/2 : ℝ) * (deriv c₀ z.1 + c₀ z.1 * q z.1) := hD
  refine ⟨a',b',c',E,D,?_,?_,?_,ed,?_,?_,?_⟩
  · filter_upwards [ha,hb,hc,ea,eb,ec,ee,Lp.coeFn_sub a' a,Lp.coeFn_sub b' b,Lp.coeFn_sub c' c]
      with z h₁ h₂ h₃ e₁ e₂ e₃ h₄ r₁ r₂ r₃
    refine ⟨?_,?_,?_,h₄⟩
    · rw [r₁,Pi.sub_apply,e₁,h₁]
      ring
    · rw [r₂,Pi.sub_apply,e₂,h₂]
      ring
    · rw [r₃,Pi.sub_apply,e₃,h₃]
      ring
  · exact ed.mono fun z hz => hz.trans (frozenHalfValue q c₀ z.1)
  · exact ee.mono fun z hz => hz.trans (frozenProductValue q c₀ p hc₀ hp z.1)
  · filter_upwards [ha,ea] with z h e
    rwa [h]
  · filter_upwards [ha,hb,eb] with z h k e
    rwa [h,k]
  · filter_upwards [hc,ec] with z h e
    rwa [h]

end DufetelleMath.MathematicalFinance
