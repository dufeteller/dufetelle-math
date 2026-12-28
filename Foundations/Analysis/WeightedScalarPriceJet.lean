/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakFiniteJetRestriction
import Foundations.Analysis.WeightedPriceTestDifference
import Foundations.Analysis.LocallyIntegrableWeightedPrice
import Foundations.Analysis.WeightedPriceSobolevBand
import Foundations.Analysis.TimeContinuousImageGraph
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Weighted scalar weak price jets with their time-continuous graph. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The spatial test functions for the scalar price weak derivatives. -/
abbrev ScalarPriceTest := {φ : ℝ → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}

variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "H" => (Lp ℝ 2 μ : Type)

private noncomputable def priceTestValue (φ : ScalarPriceTest) : H →L[ℝ] ℝ :=
  (exists_weightedPriceTestPairing hw hp φ.prop.1.continuous φ.prop.2).choose

private noncomputable def priceTestDeriv (φ : ScalarPriceTest) : H →L[ℝ] ℝ :=
  -(exists_weightedPriceTestPairing hw hp (contDiff_infty_iff_deriv.mp φ.prop.1).2.continuous φ.prop.2.deriv).choose

/-- Weighted square-integrable jets of all weak price derivatives through order `n`. -/
noncomputable def weightedScalarPriceJet (n : ℕ) :=
  weakFiniteJetGraph n (priceTestValue hw hp) (priceTestDeriv hw hp)

/-- The adjacent coordinates obey exactly the unweighted distributional identities. -/
theorem mem_weightedScalarPriceJet_iff (n : ℕ) (u : lp (fun _ : Fin (n+1) => H) ⊤) :
    u ∈ weightedScalarPriceJet hw hp n ↔
    ∀ (k : Fin n) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u k.succ x*φ x) = -(∫ x, u k.castSucc x*deriv φ x) := by
  rw [weightedScalarPriceJet,mem_weakFiniteJetGraph_iff]
  have eval (φ : ScalarPriceTest) (f : H) : priceTestValue hw hp φ f = ∫ x, f x*φ.val x :=
    (exists_weightedPriceTestPairing hw hp φ.prop.1.continuous φ.prop.2).choose_spec f
  have deval (φ : ScalarPriceTest) (f : H) : priceTestDeriv hw hp φ f = -(∫ x, f x*deriv φ.val x) := by
    change -((exists_weightedPriceTestPairing hw hp (contDiff_infty_iff_deriv.mp φ.prop.1).2.continuous
      φ.prop.2.deriv).choose f) = _
    exact congrArg Neg.neg ((exists_weightedPriceTestPairing hw hp
      (contDiff_infty_iff_deriv.mp φ.prop.1).2.continuous φ.prop.2.deriv).choose_spec f)
  exact ⟨fun h k φ hφ hc => (eval ⟨φ,hφ,hc⟩ _).symm.trans
    ((h k ⟨φ,hφ,hc⟩).trans (deval ⟨φ,hφ,hc⟩ _)), fun h k φ =>
    (eval φ _).trans ((h k φ.val φ.prop.1 φ.prop.2).trans (deval φ _).symm)⟩

/-- Reading any consecutive components as a first-order weighted graph. -/
noncomputable def weightedScalarPriceJet_adjacent {n : ℕ} (k : Fin n)
    (u : weightedScalarPriceJet hw hp n) : weightedPriceSobolevGraph hw hp :=
  ⟨(u.val k.castSucc,u.val k.succ),(mem_weightedScalarPriceJet_iff hw hp n u.val).mp u.prop k⟩

/-- Completeness of the weighted weak price space, with the maximum of the jet norms. -/
theorem completeSpace_weightedScalarPriceJet (n : ℕ) : CompleteSpace (weightedScalarPriceJet hw hp n) :=
  completeSpace_weakFiniteJetGraph n (priceTestValue hw hp) (priceTestDeriv hw hp)

/-- Bounded removal of the highest derivatives. -/
noncomputable def weightedScalarPriceJet_restrict {r n : ℕ} (h : r ≤ n) :
    weightedScalarPriceJet hw hp n →L[ℝ] weightedScalarPriceJet hw hp r :=
  weakFiniteJetRestrict (priceTestValue hw hp) (priceTestDeriv hw hp) h

@[simp]
theorem weightedScalarPriceJet_restrict_apply {r n : ℕ} (h : r ≤ n)
    (u : weightedScalarPriceJet hw hp n) (k : Fin (r+1)) :
    (weightedScalarPriceJet_restrict hw hp h u).val k =
      u.val ⟨k,k.isLt.trans_le (Nat.succ_le_succ h)⟩ := rfl

include hw hp in
/-- Two locally integrable representatives with the same compact weak
pairings agree in the weighted pivot. -/
private theorem weightedScalarPriceJet_eq_of_tests (u v : H)
    (h : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u x*φ x) = ∫ x, v x*φ x) : u = v := by
  apply Lp.ext
  apply withDensity_absolutelyContinuous _ _ |>.ae_eq
  apply ae_eq_of_integral_contDiff_smul_eq
    (locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp u))
    (locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp v))
  intro φ hφ hc
  simpa only [smul_eq_mul,mul_comm (φ _)] using h φ hφ hc

/-- Order zero determines the entire weak price jet. -/
theorem weightedScalarPriceJet_value_injective (n : ℕ) :
    Function.Injective (fun u : weightedScalarPriceJet hw hp n => u.val 0) := by
  intro u v he
  have adj (k : Fin n) (hk : u.val k.castSucc = v.val k.castSucc) : u.val k.succ = v.val k.succ := by
    apply weightedScalarPriceJet_eq_of_tests hw hp
    intro φ hφ hC
    exact ((mem_weightedScalarPriceJet_iff hw hp n u.val).mp u.prop k φ hφ hC).trans
      ((congrArg (fun z : H => -(∫ x, z x*deriv φ x)) hk).trans
        ((mem_weightedScalarPriceJet_iff hw hp n v.val).mp v.prop k φ hφ hC).symm)
  have parts (k : Fin (n+1)) : u.val k = v.val k := by
    induction k using Fin.induction with
    | zero => exact he
    | succ k ih => exact adj k ih
  exact Subtype.ext (lp.ext (funext parts))

/-- The mixed scalar price space has continuous order-`s` traces and
square-integrable order-`s+1` spatial jets of the same state. -/
noncomputable def weightedScalarPriceTimeJet {T : ℝ} (hT : 0 ≤ T) (s : ℕ) :=
  timeContinuousImageGraph hT (weightedScalarPriceJet_restrict hw hp (Nat.le_succ s))

/-- The two time norms form a complete graph. -/
theorem completeSpace_weightedScalarPriceTimeJet {T : ℝ} (hT : 0 ≤ T) (s : ℕ) :
    CompleteSpace (weightedScalarPriceTimeJet hw hp hT s) := by
  let _ := completeSpace_weightedScalarPriceJet hw hp s
  let _ := completeSpace_weightedScalarPriceJet hw hp (s+1)
  exact completeSpace_timeContinuousImageGraph hT (weightedScalarPriceJet_restrict hw hp (Nat.le_succ s))

/-- The continuous time component determines the square-integrable time
component by the weak spatial derivative identities. -/
theorem weightedScalarPriceTimeJet_trace_injective {T : ℝ} (hT : 0 ≤ T) (s : ℕ) :
    Function.Injective (fun u : weightedScalarPriceTimeJet hw hp hT s => u.val.1) := by
  intro u v he
  apply Subtype.ext
  refine Prod.ext he (Lp.ext ?_)
  let R := weightedScalarPriceJet_restrict hw hp (Nat.le_succ s)
  have hu := (mem_timeContinuousImageGraph_iff hT R _ _).mp u.prop
  have hv := (mem_timeContinuousImageGraph_iff hT R _ _).mp v.prop
  filter_upwards [hu,hv] with t hut hvt
  apply weightedScalarPriceJet_value_injective hw hp (s+1)
  have e := hut.symm.trans ((congrArg (fun c => c (clampTimeInterval hT t)) he).trans hvt)
  exact congrArg (fun a : weightedScalarPriceJet hw hp s => a.val 0) e

end DufetelleMath.Analysis
