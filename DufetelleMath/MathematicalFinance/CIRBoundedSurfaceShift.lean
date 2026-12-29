/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceCoefficientTaylor
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Uniform price translation in the norm of bounded continuous functions of time and price. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {Θ : Type*} [TopologicalSpace Θ] {M : ℝ}
local notation "X" => BoundedContinuousFunction (Θ × ℝ) ℝ

noncomputable def cirBoundedSurfaceShift (h : ℝ) : X →L[ℝ] X :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ
    ⟨fun z => (z.1,z.2+h),continuous_fst.prodMk (continuous_snd.add continuous_const)⟩

theorem cirBoundedSurfaceShift_add (a b : ℝ) :
    cirBoundedSurfaceShift (Θ := Θ) (a+b) =
      (cirBoundedSurfaceShift a).comp (cirBoundedSurfaceShift b) := by
  ext u z
  change u (z.1,z.2+(a+b)) = u (z.1,z.2+a+b)
  rw [add_assoc]

theorem continuous_cirBoundedSurfaceShift (f : X) (hm : 0 ≤ M)
    (hl : ∀ t x y, ‖f (t,x)-f (t,y)‖ ≤ M*|x-y|) :
    Continuous (fun h => cirBoundedSurfaceShift h f) := by
  refine (show LipschitzWith ⟨M,hm⟩ (fun h => cirBoundedSurfaceShift h f) from ?_).continuous
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  change ‖cirBoundedSurfaceShift x f - cirBoundedSurfaceShift y f‖ ≤ M * ‖x - y‖
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hm (norm_nonneg _))).mpr fun z => ?_
  change ‖f (z.1,z.2+x)-f (z.1,z.2+y)‖ ≤ _
  simpa only [add_sub_add_left_eq_sub,Real.norm_eq_abs] using hl z.1 (z.2+x) (z.2+y)

theorem hasDerivAt_cirBoundedSurfaceShift (f g : X) (hm : 0 ≤ M)
    (h : ∀ t x, HasDerivAt (fun y => f (t,y)) (g (t,x)) x)
    (hl : ∀ t x y, ‖g (t,x)-g (t,y)‖ ≤ M*|x-y|) :
    HasDerivAt (fun d => cirBoundedSurfaceShift d f) g 0 := by
  have he (t : Θ) : deriv (fun y => f (t,y)) = fun x => g (t,x) :=
    funext fun x => (h t x).deriv
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hs : ∀ᶠ d : ℝ in nhds 0, M * |d| ≤ ε := by
    have hc : Continuous (fun d : ℝ => M*|d|) := continuous_const.mul continuous_abs
    exact (hc.continuousAt.tendsto.eventually (gt_mem_nhds
      (show M * |(0:ℝ)| < ε by simpa using hε))).mono fun _ hd => hd.le
  filter_upwards [hs] with d hd
  rw [sub_zero,Real.norm_eq_abs]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (abs_nonneg d))).mpr ?_
  intro z
  change ‖f (z.1,z.2+d)-f (z.1,z.2+0)-d*g (z.1,z.2)‖ ≤ _
  have hx := norm_priceTaylorRemainder_le (fun y => f (z.1,y))
    (fun x => (h z.1 x).differentiableAt) hm (by rw [he]; exact hl z.1) z.2 d
  rw [he,sq,← mul_assoc] at hx
  rw [add_zero]
  exact hx.trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _))

end DufetelleMath.MathematicalFinance
