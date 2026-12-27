/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentHigherCurrentCommutators
import DufetelleMath.MathematicalFinance.PeriodicHigherEnergyDerivative

/-! The two physical current commutators as maps into the energy dual. -/

open LSV

namespace DufetelleMath.MathematicalFinance

noncomputable section

local notation "H" => periodicSobolevHn 1 1
private abbrev E := periodicSobolevH1 1 1
private abbrev F := periodicSobolevHminusOne 1 1

local instance : NormedAddCommGroup F := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
local instance : NormedSpace ℝ F := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))

/-- Pair the two `L²` currents against the gradient of an energy test. -/
def periodicTangentWeakDivergence : H 0 × H 0 →L[ℝ] F :=
  let X := periodicSobolevH0WeakDerivative 0
  let Y := periodicSobolevH0WeakDerivative 1
  let fst := ContinuousLinearMap.fst ℝ (H 0) (H 0)
  let snd := ContinuousLinearMap.snd ℝ (H 0) (H 0)
  Neg.neg (X.comp fst + Y.comp snd)

set_option synthInstance.maxHeartbeats 150000 in
private theorem periodicTangentWeakDivergence_restrict (w : H 1 × H 1) :
    let R := periodicSobolevHnRestrict 1 1 (Nat.zero_le 1)
    periodicTangentWeakDivergence (R w.1, R w.2) =
      periodicSobolevHnToHminusOne 1 1 0 (-(periodicSobolevHnDx 1 1 0 w.1 + periodicSobolevHnDy 1 1 0 w.2)) := by
  let R := periodicSobolevHnRestrict 1 1 (Nat.zero_le 1)
  let Z := periodicSobolevHnToHminusOne 1 1 0
  have hx : periodicSobolevH0WeakDerivative 0 (R w.1) = Z (periodicSobolevHnDx 1 1 0 w.1) :=
    periodicSobolevH0WeakDerivative_restrict 0 w.1
  have hy : periodicSobolevH0WeakDerivative 1 (R w.2) = Z (periodicSobolevHnDy 1 1 0 w.2) :=
    periodicSobolevH0WeakDerivative_restrict 1 w.2
  change -(periodicSobolevH0WeakDerivative 0 (R w.1) + periodicSobolevH0WeakDerivative 1 (R w.2)) =
    Z (-(periodicSobolevHnDx 1 1 0 w.1 + periodicSobolevHnDy 1 1 0 w.2))
  rw [hx, hy, map_neg, map_add]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2100000 in
/-- The order-zero strong operator identifies the compatible energy form
with the weak divergence of the `L²` current pair on every `H¹` field. -/
theorem periodicTangentWeakOperator_restrict
    (M : Fin 6 → H 2 →L[ℝ] H 2) (N : Fin 6 → H 1 →L[ℝ] H 1)
    (B : E →L[ℝ] F)
    (hB : ∀ u, B (periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide) u) =
      periodicSobolevHnToHminusOne 1 1 0 (tangentHigherSpatialOperatorFromMultipliers 0 M u))
    (hR : ∀ i, (periodicSobolevHnRestrict 1 1 (Nat.le_succ 1)).comp (M i) =
      (N i).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ 1))) (u : H 1) :
    B (periodicSobolevHnToH1 1 1 le_rfl u) =
      periodicTangentWeakDivergence (periodicTangentCurrentsFromMultipliers 0 N u) := by
  let P := periodicSobolevHnToH1 1 1 (show 1 ≤ 1 by decide)
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ 1)
  let r := periodicSobolevHnRestrict 1 1 (Nat.le_succ 0)
  let A := periodicTangentCurrentsFromMultipliers 0 N
  let J := periodicTangentCurrentsFromMultipliers 1 M
  let V := periodicTangentWeakDivergence
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 1
  let j₂ := smoothPeriodicHigherSobolevLinearMap 1 1 2
  let U := B.comp P
  let W := V.comp A
  change U u = W u
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 1).induction_on u
    (isClosed_eq U.continuous W.continuous) fun f => ?_
  have hP : P (j f) = periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide) (j₂ f) := rfl
  have hr : R (j₂ f) = j f := periodicSobolevHnRestrict_on_smooth 1 1 (Nat.le_succ 1) f
  have hc : (r (J (j₂ f)).1, r (J (j₂ f)).2) = A (R (j₂ f)) :=
    periodicTangentCurrentsFromMultipliers_restrict 0 M N hR (j₂ f)
  have he : V (r (J (j₂ f)).1, r (J (j₂ f)).2) =
      periodicSobolevHnToHminusOne 1 1 0 (tangentHigherSpatialOperatorFromMultipliers 0 M (j₂ f)) :=
    periodicTangentWeakDivergence_restrict (J (j₂ f))
  change B (P (j f)) = V (A (j f))
  exact (congrArg (fun v : E => B v) hP).trans ((hB (j₂ f)).trans
    (he.symm.trans ((congrArg (fun z : periodicSobolevHn 1 1 0 × periodicSobolevHn 1 1 0 => V z) hc).trans
      (congrArg (fun v : periodicSobolevHn 1 1 1 => V (A v)) hr))))

/-- The weak spatial commutator maps an energy Sobolev value field to the
energy dual. Its sign is the difference of the weak operator applied
after differentiation and the weak derivative of the strong operator. -/
def periodicTangentWeakSpatialCommutatorFromMultipliers
    (N G : Fin 6 → H 1 →L[ℝ] H 1) : H 1 →L[ℝ] F :=
  (-periodicTangentWeakDivergence).comp (periodicTangentCurrentCommutatorFromMultipliers 0 N G)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2800000 in
/-- The energy comparison of the differentiated physical operator and
the weak derivative of the strong operator factors through the
order-one value. This provides the commutator bound for the first
strong parabolic estimate. -/
theorem periodicTangentWeakSpatialOperator_commutator (i : Fin 2)
    (M : Fin 6 → H 2 →L[ℝ] H 2) (N G : Fin 6 → H 1 →L[ℝ] H 1)
    (B : E →L[ℝ] F)
    (hB : ∀ v, B (periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide) v) =
      periodicSobolevHnToHminusOne 1 1 0 (tangentHigherSpatialOperatorFromMultipliers 0 M v))
    (hM : let D := if i = 0 then periodicSobolevHnDx 1 1 1 else periodicSobolevHnDy 1 1 1
      ∀ j, D.comp (M j) = (N j).comp D + (G j).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ 1)))
    (hR : ∀ j, (periodicSobolevHnRestrict 1 1 (Nat.le_succ 1)).comp (M j) =
      (N j).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ 1))) (u : H 2) :
    B (periodicSobolevH2EnergyDerivative i u) -
      periodicSobolevH0WeakDerivative i (tangentHigherSpatialOperatorFromMultipliers 0 M u) =
        periodicTangentWeakSpatialCommutatorFromMultipliers N G
          (periodicSobolevHnRestrict 1 1 (Nat.le_succ 1) u) := by
  let X := periodicSobolevHnDx 1 1
  let Y := periodicSobolevHnDy 1 1
  let D := if i = 0 then X 1 else Y 1
  let d := if i = 0 then X 0 else Y 0
  let U := periodicTangentCurrentsFromMultipliers 1 M u
  let W := periodicTangentCurrentsFromMultipliers 0 N (D u)
  let Q := periodicSobolevH0WeakDerivative i
  let V := periodicTangentWeakDivergence
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ 1)
  let C := periodicTangentCurrentCommutatorFromMultipliers 0 N G
  have ex : Q (X 0 U.1) = periodicSobolevH0WeakDerivative 0 (d U.1) := by
    fin_cases i
    · rfl
    · exact (periodicSobolevH0WeakDerivative_dx_comp_dy U.1).symm
  have ey : Q (Y 0 U.2) = periodicSobolevH0WeakDerivative 1 (d U.2) := by
    fin_cases i
    · exact periodicSobolevH0WeakDerivative_dx_comp_dy U.2
    · rfl
  have eU : Q (tangentHigherSpatialOperatorFromMultipliers 0 M u) = V (d U.1, d U.2) := by
    change Q (-(X 0 U.1 + Y 0 U.2)) =
      -(periodicSobolevH0WeakDerivative 0 (d U.1) + periodicSobolevH0WeakDerivative 1 (d U.2))
    rw [map_neg, map_add, ex, ey]
  have eW : B (periodicSobolevH2EnergyDerivative i u) = V W :=
    periodicTangentWeakOperator_restrict M N B hB hR (D u)
  have eq : (d U.1,d U.2) - W = C (R u) := by
    fin_cases i
    · exact periodicTangentCurrent_dx_commutator 0 M N G hM hR u
    · exact periodicTangentCurrent_dy_commutator 0 M N G hM hR u
  change B (periodicSobolevH2EnergyDerivative i u) - Q (tangentHigherSpatialOperatorFromMultipliers 0 M u) =
    -V (C (R u))
  rw [eW, eU, ← map_sub, ← eq, ← map_neg, neg_sub]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- The weak commutator depends continuously on the multipliers and their
differentiated multipliers. -/
theorem continuous_periodicTangentWeakSpatialCommutatorFromMultipliers {P : Type*} [TopologicalSpace P]
    (N G : P → Fin 6 → H 1 →L[ℝ] H 1) (hN : Continuous N) (hG : Continuous G) :
    Continuous (fun p => periodicTangentWeakSpatialCommutatorFromMultipliers (N p) (G p)) :=
  continuous_const.clm_comp (continuous_periodicTangentCurrentCommutatorFromMultipliers 0 N G hN hG)

end
end DufetelleMath.MathematicalFinance
