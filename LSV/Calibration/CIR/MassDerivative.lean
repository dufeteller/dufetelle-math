/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassExpression

/-!
# Homogeneity and differentiation of expressions along positive mass paths
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Truncated
open scoped ContDiff
variable {ι : Type} [Fintype ι] {p q : ι → ℝ} {a b : ι → ℝ}

namespace Expr
variable (u : Expr ι) (j : ι) (v : ι → ℝ)


open Chain.Many (lift quot)

omit [Fintype ι] in
theorem unchanged (o : ι) (hp : ∀ i, 0 < p i) : u.eval (quot p o) = u.eval p := by
  induction u with
  | const _ => rfl
  | ratio i k c =>
    simp only [eval,quot,log_div (hp _).ne' (hp _).ne',sub_sub_sub_cancel_right]
  | minus _ _ h g => simp only [eval,h,g]
  | plus _ _ h g => simp only [eval,h,g]
  | times _ _ h g => simp only [eval,h,g]
  | apply _ _ _ h => simp only [eval,h]

omit [Fintype ι] in
theorem lift_mass (o : ι) (hp : ∀ i, 0 < p i) :
    lift (u.mass j) o p = u.mass j p := by
  rw [lift,mass,u.unchanged o hp,quot,← mul_assoc,mul_div_cancel₀ _ (hp o).ne']
  rfl

omit [Fintype ι] in
theorem unit_value (i : ι) (hp : ∀ i, 0 < p i) :
    (unitRatio j v i).eval p = v i*(p j/p i) := by
  simp only [unitRatio,eval,sub_zero,← log_div (hp _).ne' (hp _).ne',
    exp_log (div_pos (hp _) (hp _))]

omit [Fintype ι] in
theorem euler (hp : ∀ i, 0 < p i) : (u.scaled j p).eval p = 0 := by
  induction u with
  | const _ => rfl
  | ratio i k _ =>
    rw [scaled,eval,unit_value _ _ _ hp,unit_value _ _ _ hp,
      mul_div_cancel₀ _ (hp i).ne',mul_div_cancel₀ _ (hp k).ne',sub_self]
  | minus _ _ h g => simp only [scaled,eval,h,g,sub_zero]
  | plus _ _ h g => simp only [scaled,eval,h,g,add_zero]
  | times _ _ h g => simp only [scaled,eval,h,g,zero_mul,mul_zero,add_zero]
  | apply _ _ _ h => simp only [scaled,eval,h,mul_zero]

omit [Fintype ι] in
theorem along {t : ℝ} {f : ℝ → ι → ℝ} (hp : ∀ i, 0 < f t i)
    (hf : ∀ i, HasDerivAt (fun s => f s i) (v i) t) :
    HasDerivAt (fun s => u.eval (f s)) ((u.scaled j v).eval (f t)/f t j) t := by
  have hj := hp j
  induction u with
  | const x =>
    simp only [scaled,eval,zero_div]
    exact hasDerivAt_const _ _
  | ratio i k c =>
    rw [scaled,eval,unit_value _ _ _ hp,unit_value _ _ _ hp]
    convert (((hf i).log (hp i).ne').sub ((hf k).log (hp k).ne')).sub_const c using 1
    all_goals
      have := hp i
      have := hp k
      first | rfl | field_simp
  | minus u w h g =>
    rw [scaled,eval,sub_div]
    exact h.sub g
  | plus u w h g =>
    rw [scaled,eval,add_div]
    exact h.add g
  | times u w h g =>
    simp only [scaled,eval]
    convert h.mul g using 1
    ring
  | apply f hf u h =>
    simp only [scaled,eval,mul_div_assoc]
    exact ((hf.differentiable (by simp)) _).hasDerivAt.comp t h

omit [Fintype ι] in
theorem derivative {t : ℝ} {f : ℝ → ι → ℝ} (hp : ∀ i, 0 < f t i)
    (hf : ∀ i, HasDerivAt (fun s => f s i) (v i) t) :
    HasDerivAt (fun s => u.mass j (f s)) ((u.variation j v).eval (f t)) t := by
  have he := (hf j).fun_mul (u.along j v hp hf)
  rw [mul_div_cancel₀ _ (hp j).ne'] at he
  exact he

end Expr

end Truncated
end
end LSV.Calibration.CIR
