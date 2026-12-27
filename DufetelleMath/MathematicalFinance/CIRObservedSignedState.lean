/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSmallIncrement
import DufetelleMath.MathematicalFinance.CIRSignedRankData
import DufetelleMath.MathematicalFinance.CIRObservedMarketBranch

/-! Reconstruction of signed flux data from the actual market fixed point. -/

open Metric
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

variable {X Z Y Ω ι Θ κ : Type} {W : ι → Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : PointwiseBanachAlgebraData Z Ω)
    (p : ∀ j, Θ → κ → Z → W j) (a b : ∀ j, Θ → κ → X → W j)
    (R : Z → Z → Y → Prop) (V : Z → Z → X → Y → Prop) (U : Y → X → Prop)
    (stationary : Bool) (η : ℝ)

/-- The relative moments, the values and the actual positive scalar profiles. -/
def IsCIRRelativeCalibration (h m k w y : Ω → ℝ) : Prop :=
  ∀ t, let q := (1+h t)*(1+m t)/(1+k t)
    |h t| ≤ 1/2 ∧ |m t| ≤ 1/2 ∧ |k t| ≤ 1/2 ∧
    0 < q ∧ 1+w t = q ∧ 1+y t = Real.sqrt q

/-- State observations in the unscaled spaces. The moment coordinates,
rank data, center, signed sum and inverse equation all refer to this state. -/
def IsObservedSignedState (h : Ω → ℝ) (x : X) : Prop :=
  ∃ (m k v r w y : Z) (f center pure product rank : Y),
    (∀ j t i, p j t i m = a j t i x) ∧ (∀ j t i, p j t i k = b j t i x) ∧
    (v,r) = cirRankData m k ∧ ‖(w,y)‖ ≤ η ∧
    IsCIRRelativeCalibration h (D.eval m) (D.eval k) (D.eval w) (D.eval y) ∧
    (if stationary then R D.one D.one center else center = 0) ∧
    R w y pure ∧ V w y x product ∧ R v r rank ∧
    f = -(center + (pure+product) + rank) ∧ U f x

variable [CompleteSpace Z] [CompleteSpace X] (P Q : X →L[ℝ] Z)
    (S : (Z × Z) →L[ℝ] Y) (B : (Z × Z) →L[ℝ] X →L[ℝ] Y) (T : Y →L[ℝ] X)
    {K L C N r d δ : ℝ}

local notation "A" => PointwiseBanachAlgebra D
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)
local notation "J" => (PointwiseBanachAlgebra.toBaseCLM D).prodMap (PointwiseBanachAlgebra.toBaseCLM D)
local notation "F" => (if stationary then S (D.one,D.one) else 0)
local notation "M" => (D.bound : ℝ) * max K L

omit [CompleteSpace X] in
private theorem moment_eval_le (hP : ‖P‖ ≤ K) {x : X} (hx : ‖x‖ ≤ r)
    (hb : (D.bound : ℝ) * K * r ≤ 1/2) (t : Ω) : |D.eval (P x) t| ≤ 1/2 := by
  refine (norm_algHom_apply_le (ev t) (PointwiseBanachAlgebra.ofBaseCLM D (P x))).trans ?_
  change (D.bound : ℝ)*‖P x‖ ≤ 1/2
  rw [mul_assoc] at hb
  exact (mul_le_mul_of_nonneg_left ((P.le_opNorm x).trans
    (mul_le_mul hP hx (norm_nonneg _) ((norm_nonneg P).trans hP))) D.bound.coe_nonneg).trans hb

theorem isObservedSignedState_of_fixedPoint (hP : ‖P‖ ≤ K) (hQ : ‖Q‖ ≤ L)
    (ep : ∀ x j t i, p j t i (P x) = a j t i x) (eq : ∀ x j t i, p j t i (Q x) = b j t i x)
    (es : ∀ z w, R z w (S (z,w))) (eb : ∀ z w x, V z w x (B (z,w) x))
    (et : ∀ y, U y (T y))
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hr : IsCIRBranchRadius M C N r d δ)
    (hi : r ≤ cirIncrementRadius M η) (hη : 0 < η)
    (h : A) (g : Ω → ℝ) (x : X) (eh : ∀ t, ev t h = g t) (hh : ‖h‖ ≤ d) (hx : ‖x‖ ≤ r)
    (hf : IsCIRSourceFixedPoint D P Q S B (-T) F h x) :
    IsObservedSignedState D p a b R V U stationary η g x := by
  obtain ⟨v,hv,he⟩ := (isCIRSourceFixedPoint_neg_decomposed D P Q S B T F h x).mp hf
  let z := J v
  let l := cirRankData (P x) (Q x)
  let f := -(F + (S z + B z x) + S l)
  have hz := IsCIRPositivePair.norm_base_lt_of_branch D P Q hP hQ hC hN hr hi hη hh hx hv
  refine ⟨P x,Q x,l.1,l.2,z.1,z.2,f,F,S z,B z x,S l,ep x,eq x,rfl,hz.le,?_,?_,
    es _ _,eb _ _ _,es _ _,rfl,?_⟩
  · intro t
    have hh' : |g t| ≤ 1/2 := by
      rw [← eh t]
      exact (norm_algHom_apply_le (ev t) h).trans (hh.trans (hr.1.market_le.trans hr.1.half))
    have hm := moment_eval_le D P (hP.trans (le_max_left K L)) hx hr.1.moments t
    have hk := moment_eval_le D Q (hQ.trans (le_max_right K L)) hx hr.1.moments t
    have hc := hv t
    dsimp only at hc ⊢
    rw [eh t,map_add,map_add,map_one] at hc
    exact ⟨hh',hm,hk,hc⟩
  · cases stationary
    · rfl
    · exact es _ _
  · exact he.symm ▸ et f

end DufetelleMath.MathematicalFinance
