/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceJet
import Foundations.Analysis.LpTopAnalytic

/-! The market space of bounded weak price derivatives through order n+1. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

local notation "H" => (Lp ℝ ∞ (volume : Measure ℝ) : Type)
local notation "J[" n "]" => (Fin (n+2) → H)

private noncomputable def marketTestPair {β : ℝ → ℝ} (hβ : Continuous β)
    (hc : HasCompactSupport β) : H →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing volume ∞ 1).flip
    ((hβ.memLp_of_hasCompactSupport hc : MemLp β 1 volume).toLp β)

private theorem marketTestPair_apply {β : ℝ → ℝ} (hβ : Continuous β)
    (hc : HasCompactSupport β) (u : H) :
    marketTestPair hβ hc u = ∫ x, u x * β x := by
  rw [marketTestPair,ContinuousLinearMap.flip_apply,ContinuousLinearMap.lpPairing_eq_integral]
  have h : MemLp β 1 volume := hβ.memLp_of_hasCompactSupport hc
  exact integral_congr_ae (h.coeFn_toLp.mono fun x hx => congrArg (u x * ·) hx)

private noncomputable def marketWeakTest (n : ℕ) (k : Fin (n+1)) (β : ScalarPriceTest) :
    J[n] →L[ℝ] ℝ :=
  (marketTestPair β.prop.1.continuous β.prop.2).comp (ContinuousLinearMap.proj k.succ) +
    (marketTestPair (contDiff_infty_iff_deriv.mp β.prop.1).2.continuous β.prop.2.deriv).comp
      (ContinuousLinearMap.proj k.castSucc)

private theorem marketWeakTest_apply (n : ℕ) (k : Fin (n+1)) (β : ScalarPriceTest) (u : J[n]) :
    marketWeakTest n k β u =
      (∫ x, u k.succ x * β.val x) + (∫ x, u k.castSucc x * deriv β.val x) := by
  simp only [marketWeakTest,add_apply,ContinuousLinearMap.comp_apply,
    marketTestPair_apply,ContinuousLinearMap.proj_apply]

/-- The order n+1 real Sobolev market space with the maximum of the essential
suprema of the function and all of its weak derivatives. -/
noncomputable def weakMarketSpace (n : ℕ) :
    Submodule ℝ (Fin (n+2) → Lp ℝ ∞ (volume : Measure ℝ)) :=
  ⨅ k : Fin (n+1), ⨅ β : ScalarPriceTest, (marketWeakTest n k β).ker

/-- Membership imposes exactly the consecutive distributional derivative tests. -/
theorem mem_weakMarketSpace_iff (n : ℕ) (u : J[n]) :
    u ∈ weakMarketSpace n ↔ ∀ (k : Fin (n+1)) (β : ℝ → ℝ),
      ContDiff ℝ ∞ β → HasCompactSupport β →
      (∫ x, u k.succ x * β x) = -(∫ x, u k.castSucc x * deriv β x) := by
  simp only [weakMarketSpace,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,
    marketWeakTest_apply,add_eq_zero_iff_eq_neg]
  exact ⟨fun h k β hβ hc => h k ⟨β,hβ,hc⟩,fun h k β => h k β.val β.prop.1 β.prop.2⟩

theorem weakMarketSpace_test (n : ℕ) (u : weakMarketSpace n) (k : Fin (n+1)) :
    ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β →
      (∫ x, u.val k.succ x * β x) = -(∫ x, u.val k.castSucc x * deriv β x) :=
  (mem_weakMarketSpace_iff n u.val).mp u.prop k

theorem isClosed_weakMarketSpace (n : ℕ) : IsClosed (weakMarketSpace n : Set J[n]) := by
  simp only [weakMarketSpace,Submodule.coe_iInf]
  exact isClosed_iInter fun k => isClosed_iInter fun β => (marketWeakTest n k β).isClosed_ker

instance completeSpace_weakMarketSpace (n : ℕ) : CompleteSpace (weakMarketSpace n) :=
  (isClosed_weakMarketSpace n).completeSpace_coe

theorem weakMarketSpace_norm_le_iff (n : ℕ) (u : weakMarketSpace n) {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ k, ‖u.val k‖ ≤ C :=
  pi_norm_le_iff_of_nonneg hC

theorem weakMarketSpace_coord_le (n : ℕ) (u : weakMarketSpace n) (k : Fin (n+2)) :
    ‖u.val k‖ ≤ ‖u‖ :=
  norm_le_pi_norm u.val k

theorem weakMarketSpace_coord_le_ae (n : ℕ) (u : weakMarketSpace n) (k : Fin (n+2)) :
    ∀ᵐ x ∂volume, ‖u.val k x‖ ≤ ‖u‖ :=
  (ae_norm_le_norm_LpTop volume (u.val k)).mono fun _ hx =>
    hx.trans (weakMarketSpace_coord_le n u k)

/-- The order-zero coordinate determines every weak derivative, as an L∞ class. -/
theorem weakMarketSpace_value_injective (n : ℕ) :
    Function.Injective (fun u : weakMarketSpace n => u.val 0) := by
  intro u v he
  have adj (k : Fin (n+1)) (hk : u.val k.castSucc = v.val k.castSucc) :
      u.val k.succ = v.val k.succ := by
    apply Lp.ext
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp (u.val k.succ)).locallyIntegrable le_top)
      ((Lp.memLp (v.val k.succ)).locallyIntegrable le_top)
    intro β hβ hc
    have hu := weakMarketSpace_test n u k β hβ hc
    rw [hk] at hu
    simpa only [smul_eq_mul,mul_comm (β _)] using hu.trans (weakMarketSpace_test n v k β hβ hc).symm
  apply Subtype.ext
  funext k
  induction k using Fin.induction with
  | zero => exact he
  | succ k ih => exact adj k ih

end DufetelleMath.Analysis
