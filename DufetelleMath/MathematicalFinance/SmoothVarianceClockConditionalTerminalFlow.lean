/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockConditionalTerminalFlow
import DufetelleMath.MathematicalFinance.VarianceClockReservedGaussianSmooth

/-! Smooth measurable terminal families on variance-clock control lines. -/

open Set MeasureTheory
open scoped ContDiff Interval

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

/-- A reserved terminal family can be jointly measurable in the frozen
background and jointly C³ on each control line and reserve. Both
properties refer to the same dissipative path. -/
theorem exists_smooth_measurable_varianceClock_reserved_terminal_family
    {E : Type*} [MeasurableSpace E] {T : ℝ} (hT : 0 ≤ T)
    (u input : ℝ → E → C(Icc (0 : ℝ) T,ℝ)) (q V : E → C(Icc (0 : ℝ) T,ℝ))
    (huM : Measurable (Function.uncurry u)) (hiM : Measurable (Function.uncurry input))
    (hqM : Measurable q) (hVM : Measurable V)
    (huC : ∀ e, ContDiff ℝ 3 (fun t => u t e)) (hiC : ∀ e, ContDiff ℝ 3 (fun t => input t e))
    {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a)
    {L K B S C lo hi : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hSign : ∀ z, 0 ≤ deriv a z ∧ deriv a z ≤ S)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|)
    (hLip' : ∀ x y, |deriv a x-deriv a y| ≤ K*|x-y|)
    (hBound : ∀ x, |a x| ≤ B)
    (hu : ∀ t e s, lo ≤ u t e s ∧ u t e s ≤ hi)
    (hq : ∀ e s, 0 ≤ q e s) (hV : ∀ e s, 0 ≤ V e s)
    (hDamp : ∀ t e s, (u t e s)^2*V e s*S ≤ C*q e s)
    (hA : ∀ e, 0 < ∫ s in (0 : ℝ)..T,q e (projIcc 0 T hT s)) :
    let I := Icc (0 : ℝ) T
    let cl := projIcc 0 T hT
    let tT : I := ⟨T,hT,le_rfl⟩
    let A := fun e => ∫ s in (0 : ℝ)..T,q e (cl s)
    let D := fun t e (r : I) => (∫ s in (0 : ℝ)..r.val,u t e (cl s)*q e (cl s))/Real.sqrt (A e)
    ∃ (F : ℝ × E → ℝ ≃o ℝ) (J : ℝ × E → ℝ → ℝ) (Z : ℝ × E → ℝ → C(I,ℝ)),
      (∀ t e g r, Z (t,e) g r = input t e r+g*D t e r-
        ∫ s in (0 : ℝ)..r.val,(u t e (cl s))^2*V e (cl s)*a (Z (t,e) g (cl s))) ∧
      (∀ t e g, F (t,e) g = Z (t,e) g tT ∧ HasDerivAt (F (t,e)) (J (t,e) g) g ∧
        lo*Real.sqrt (A e)/(1+C*A e) ≤ J (t,e) g ∧ J (t,e) g ≤ hi*Real.sqrt (A e)) ∧
      Measurable (Function.uncurry Z) ∧ Measurable (fun z : (ℝ × E) × ℝ => F z.1 z.2) ∧
      Measurable (Function.uncurry J) ∧
      (∀ e, ContDiff ℝ 3 (fun z : ℝ × ℝ => Z (z.1,e) z.2)) ∧
      (∀ e, ContDiff ℝ 3 (fun z : ℝ × ℝ => F (z.1,e) z.2)) := by
  intro I cl tT A D
  let P := C(I,ℝ)
  let w := fun z : ℝ × E => (u z.1 z.2)^2*V z.2
  have hwM : Measurable w := (huM.pow_const 2).mul (hVM.comp measurable_snd)
  have hDa (x : ℝ) : HasDerivAt a (deriv a x) x := ((ha.differentiable (by norm_num)) x).hasDerivAt
  have ha₁ : Continuous (deriv a) := ha.continuous_deriv (by norm_num)
  obtain ⟨F,J,Z,hZ,hF',hmZ,hmF,hmJ,_,_⟩ := exists_measurable_varianceClock_reserved_terminal_family
    hT (Function.uncurry u) (q ∘ Prod.snd) w (Function.uncurry input)
    huM (hqM.comp measurable_snd) hwM hiM hDa ha₁ hL hK hB hC hlo hhi hSign hLip hLip' hBound
    (fun z s => hu z.1 z.2 s) (fun z s => hq z.2 s)
    (fun z s => mul_nonneg (sq_nonneg _) (hV z.2 s)) (fun z s => hDamp z.1 z.2 s)
    (fun z => hA z.2)
  have hZC (e : E) : ContDiff ℝ 3 (fun z : ℝ × ℝ => Z (z.1,e) z.2) := by
    obtain ⟨X,hXC,hXeq⟩ := exists_contDiff_varianceClock_reserved_flow hT (fun t => u t e)
      (fun t => input t e) (q e) (V e) (hV e) (by decide : (3 : ℕ) ≠ 0) ha (huC e) (hiC e)
      (fun z => (hSign z).1) hL hB hLip hBound
    have hEq : (fun z : ℝ × ℝ => Z (z.1,e) z.2) = X := by
      funext z
      let drive : P := (Real.sqrt (A e))⁻¹ • timePrimitiveContinuousMap hT (u z.1 e*q e)
      let inp := input z.1 e+z.2 • drive
      let weight := (u z.1 e)^2*V e
      have hDrive (r : I) : drive r = D z.1 e r := by
        change (Real.sqrt (A e))⁻¹*(∫ s in (0 : ℝ)..r.val,u z.1 e (cl s)*q e (cl s)) = _
        dsimp only [D]
        rw [div_eq_mul_inv,mul_comm]
      have hInp (r : I) : inp r = input z.1 e r+z.2*D z.1 e r := by
        change input z.1 e r+z.2*drive r = _
        rw [hDrive]
      refine eq_dissipative_lamperti_paths hT inp weight (Z (z.1,e) z.2) (X z) hDa ha₁
        (fun x => (hSign x).1) (fun r => mul_nonneg (sq_nonneg _) (hV e r)) (fun r => ?_) (fun r => ?_)
      · rw [hInp]
        exact hZ (z.1,e) z.2 r
      · rw [hInp]
        exact hXeq z.1 z.2 r
    rw [hEq]
    exact hXC
  refine ⟨F,J,Z,fun t e g r => hZ (t,e) g r,fun t e g => hF' (t,e) g,hmZ,hmF,hmJ,hZC,?_⟩
  intro e
  have hEq : (fun z : ℝ × ℝ => F (z.1,e) z.2) = fun z => Z (z.1,e) z.2 tT :=
    funext (fun z => (hF' (z.1,e) z.2).1)
  rw [hEq]
  exact (ContinuousMap.evalCLM ℝ tT : P →L[ℝ] ℝ).contDiff.comp (hZC e)

end DufetelleMath.MathematicalFinance
