/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingScalarRoot

/-! Every finite Lipschitz price jet of a uniformly positive variance surface yields the square root jet. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι Θ : Type*} [MetricSpace Θ] {n : ℕ} {f g : ι → Θ → ℝ → ℝ}
local notation "Dx[" u "]" => fun (i : ι) (t : Θ) => deriv ((u) i t)

theorem HasCIRPriceDerivatives.invRoot (hf : HasCIRPriceDerivatives n f)
    {m : ℝ} (hm : 0 < m) (hb : ∀ i t x, m ≤ f i t x) :
    HasCIRPriceDerivatives n (fun i t x => (Real.sqrt (f i t x))⁻¹) := by
  induction n with
  | zero => exact hf.invRoot_zero hm hb
  | succ n ih =>
    have h := ih (hf.of_le (Nat.le_succ n))
    have hg := ((((hf.priceDeriv.mul h).mul h).mul h).const_mul (-1/2))
    refine ((hf.of_le (Nat.zero_le _)).invRoot_zero hm hb).succ hg ?_
    intro i t x
    have hx := hm.trans_le (hb i t x)
    have hd := (((hf.differentiable i t x).hasDerivAt).sqrt hx.ne').inv (Real.sqrt_pos.mpr hx).ne'
    convert hd using 1
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem HasCIRPriceDerivatives.sqrt (hf : HasCIRPriceDerivatives n f)
    {m : ℝ} (hm : 0 < m) (hb : ∀ i t x, m ≤ f i t x) :
    HasCIRPriceDerivatives n (fun i t x => Real.sqrt (f i t x)) := by
  have he : (fun i t x => f i t x * (Real.sqrt (f i t x))⁻¹) =
      fun i t x => Real.sqrt (f i t x) := by
    funext i t x
    have hx := hm.trans_le (hb i t x)
    rw [← div_eq_mul_inv,div_eq_iff (Real.sqrt_pos.mpr hx).ne',Real.mul_self_sqrt hx.le]
  exact he ▸ hf.mul (hf.invRoot hm hb)

end DufetelleMath.MathematicalFinance
