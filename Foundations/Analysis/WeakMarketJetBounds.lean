/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakMarketJets

/-! Every continuous Sobolev coordinate, including the last one, is Lipschitz with the original market norm. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

theorem weakMarketRepresentative_lipschitz (n : ℕ) (u : weakMarketSpace n)
    (k : Fin (n+1)) (x y : ℝ) :
    ‖weakMarketRepresentative n k u x - weakMarketRepresentative n k u y‖ ≤ ‖u‖ * |x-y| := by
  let f := u.val k.castSucc
  let g := u.val k.succ
  have hf := (Lp.memLp f).locallyIntegrable le_top
  have hg := (Lp.memLp g).locallyIntegrable le_top
  obtain ⟨c,he,_,_⟩ := LSV.weak_derivative_has_ac_representative f g hf hg
    (weakMarketSpace_test n u k)
  have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
    (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hc : Continuous (fun z => c + ∫ w in 0..z, g w) :=
    continuous_const.add (intervalIntegral.continuous_primitive hi 0)
  have eq := ((weakMarketRepresentative n k u).continuous.ae_eq_iff_eq volume hc).mp
    ((weakMarketRepresentative_ae n k u).symm.trans he)
  rw [congrFun eq x,congrFun eq y,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 y) (hi y x),add_sub_cancel_left]
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae
    ((weakMarketSpace_coord_le_ae n u k.succ).mono fun _ hz _ => hz)

theorem iteratedDeriv_weakMarketRepresentative (n : ℕ) (u : weakMarketSpace n)
    (k : ℕ) (hk : k ≤ n) :
    iteratedDeriv k (weakMarketRepresentative n 0 u) =
      ⇑(weakMarketRepresentative n ⟨k,Nat.lt_succ_of_le hk⟩ u) := by
  induction k with
  | zero => exact iteratedDeriv_zero
  | succ k ih =>
    rw [iteratedDeriv_succ,ih (Nat.le_of_succ_le hk)]
    exact funext fun x => (hasDerivAt_weakMarketRepresentative n ⟨k,hk⟩ u x).deriv

end DufetelleMath.Analysis
