/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Quotient

/-!
# The conditional and integrated forms of the source estimate (5.2)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable {α b j k ε : ℝ} (hα : 0 < α) (hb : 1 < b) (hj : j.HolderConjugate k)
  (hg : j*(1+1/α)/b < 1) (hε : 0 < ε)
include hα hb hj hg hε

theorem absorb :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Slice, S.mode = .weighted → Integrable (S.budget α b) ray →
      ∀ t J : ℝ, t^2*J^2*S.ratio ≤ ε*(S.total α b-1) + C + |t*J|^(2*k) := by
  have hp := hj.pos
  have hb' := one_pos.trans hb
  obtain ⟨C,hC,h⟩ := sublinear (by positivity) hg
    (by positivity : 0 < ((2:ℝ)^b * 2)^(j/b)) hε
  refine ⟨C,hC,fun S hw hi t J => ?_⟩
  have hr := S.ratio_power hw hα hb hi hp
  have hh := young_inequality_of_nonneg S.ratio_nonneg (sq_nonneg (t*J)) hj
  have he : |t*J|^(2*k) = ((t*J)^2)^k := by
    rw [rpow_mul (abs_nonneg _),rpow_two,sq_abs]
  rw [he,← mul_pow,mul_comm _ S.ratio]
  exact hh.trans (add_le_add ((div_le_self (rpow_nonneg S.ratio_nonneg _) hj.lt.le).trans
    (hr.trans (h _ (S.total_ge hi)))) (div_le_self (by positivity) hj.symm.lt.le))

/-- The measure is the prescribed law at one date. The constant only
depends on exponents and the requested absorption coefficient. -/
theorem source :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ProbabilityMeasure ℝ) (S : ℝ → Slice) (J : ℝ → ℝ) (t : ℝ),
      (∀ᵐ x ∂(Q : Measure ℝ), (S x).mode = .weighted ∧ Integrable ((S x).budget α b) ray) →
      Integrable (fun x => (S x).total α b) (Q : Measure ℝ) →
      Integrable (fun x => |t*J x|^(2*k)) (Q : Measure ℝ) →
      AEStronglyMeasurable (fun x => t^2*(J x)^2*(S x).ratio) (Q : Measure ℝ) →
      Integrable (fun x => t^2*(J x)^2*(S x).ratio) (Q : Measure ℝ) ∧
        (∫ x, t^2*(J x)^2*(S x).ratio ∂(Q : Measure ℝ)) ≤
          ε*((∫ x, (S x).total α b ∂(Q : Measure ℝ))-1) + C +
            ∫ x, |t*J x|^(2*k) ∂(Q : Measure ℝ) := by
  obtain ⟨C,hC,h⟩ := absorb hα hb hj hg hε
  refine ⟨C,hC,fun Q S J t hs hi hu hm => ?_⟩
  have h₁ := (hi.sub (integrable_const (1:ℝ))).const_mul ε
  have h₂ := h₁.add (integrable_const C)
  have he : ∀ᵐ x ∂(Q : Measure ℝ), t^2*(J x)^2*(S x).ratio ≤
      ε*((S x).total α b-1) + C + |t*J x|^(2*k) :=
    hs.mono fun x hx => h _ hx.1 hx.2 _ _
  have hf := (h₂.add hu).mono' hm (he.mono fun x hx =>
    (Real.norm_of_nonneg (mul_nonneg (by positivity) (S x).ratio_nonneg)).trans_le hx)
  refine ⟨hf,(integral_mono_ae hf (h₂.add hu) he).trans_eq ?_⟩
  rw [integral_add' h₂ hu,integral_add' h₁ (integrable_const C),integral_const_mul,
    integral_sub' hi (integrable_const (1:ℝ))]
  simp

end Slice
end
end LSV.Calibration.CIR
