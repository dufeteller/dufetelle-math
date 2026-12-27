/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedSourceSign
import DufetelleMath.MathematicalFinance.CIRObservedSignedState

/-! Reconstruction of signed fluxes and scalar profiles for marked solutions. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

variable {X Z Y E Ω ι Θ κ : Type} {W : ι → Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : PointwiseBanachAlgebraData Z Ω)
    (p : ∀ j, Θ → κ → Z → W j) (a b : ∀ j, Θ → κ → X → W j)
    (R : Z → Z → Y → Prop) (V : Z → Z → X → Y → Prop) (U : Y → X → Prop)
    (stationary : Bool) (r : ℝ)
    (W₀ : Z → Z → X → Y → Prop) (N : X → Z → Prop)

/-- The marked denominator and the positive scalar factors are evaluated
with the same state and the same input. -/
def IsCIRMarkedCalibration (h m k l w y : Ω → ℝ) : Prop :=
  ∀ t, let d := 1 + (k t + l t)
       let q := (1+h t)*(1+m t)/d
       0 < d ∧ 0 < q ∧ 1+w t = q ∧ 1+y t = Real.sqrt q

/-- The extra contribution uses the full pair of multipliers, whereas
the rank correction retains the original two reference moments. -/
def IsObservedPerturbedState (h : Ω → ℝ) (x : X) (w y : Z) : Prop :=
  ∃ (m k l v u : Z) (f center pure product rank extra : Y),
    (∀ j t i, p j t i m = a j t i x) ∧ (∀ j t i, p j t i k = b j t i x) ∧ N x l ∧
    (v,u) = cirRankData m k ∧ ‖(w,y)‖ ≤ r ∧
    IsCIRMarkedCalibration h (D.eval m) (D.eval k) (D.eval l) (D.eval w) (D.eval y) ∧
    (if stationary then R D.one D.one center else center = 0) ∧
    R w y pure ∧ V w y x product ∧ R v u rank ∧ W₀ (D.one+w) (D.one+y) x extra ∧
    f = -(center + (pure+product) + rank + extra) ∧ U f x

variable (P Q : X →L[ℝ] Z) (S : (Z × Z) →L[ℝ] Y) (B : (Z × Z) →L[ℝ] X →L[ℝ] Y)
    (T : Y →L[ℝ] X)

local notation "A" => PointwiseBanachAlgebra D
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)
local notation "J" => (PointwiseBanachAlgebra.toBaseCLM D).prodMap (PointwiseBanachAlgebra.toBaseCLM D)
local notation "F" => (if stationary then S (D.one,D.one) else 0)
local notation "K" => PointwiseBanachAlgebra.ofBaseCLM D

theorem isObservedPerturbedState_of_marked
    (ep : ∀ x j t i, p j t i (P x) = a j t i x) (eq : ∀ x j t i, p j t i (Q x) = b j t i x)
    (es : ∀ z w, R z w (S (z,w))) (eb : ∀ z w x, V z w x (B (z,w) x))
    (et : ∀ y, U y (T y))
    (h : E →L[ℝ] A) (G : E × (Z × Z) × X → Y) (m : E × X → Z) (e : E)
    (g : Ω → ℝ) (x : X) (v : A × A)
    (eg : ∀ z w x, W₀ z w x (G (e,(z,w),x))) (em : N x (m (e,x)))
    (eh : ∀ t, ev t (h e) = g t) (hv : ‖v‖ ≤ r)
    (hd : ∀ t, 0 < 1 + ev t (K (Q x) + K (m (e,x))))
    (hf : IsCIRMarkedSourceState D P Q S B (-T) F h G m e x v) :
    IsObservedPerturbedState D p a b R V U stationary r W₀ N g x (J v).1 (J v).2 := by
  let z := J v
  let l := cirRankData (P x) (Q x)
  let extra := G (e,J (1+v.1,1+v.2),x)
  let f := -(F + (S z + B z x) + S l + extra)
  have he : x = T f := IsCIRMarkedSourceState.signed D P Q S B T F h G m hf
  refine ⟨P x,Q x,m (e,x),l.1,l.2,f,F,S z,B z x,S l,extra,ep x,eq x,em,rfl,?_,?_,?_,
    es _ _,eb _ _ _,es _ _,eg _ _ _,rfl,?_⟩
  · exact (max_le_max (PointwiseBanachAlgebra.norm_val_le v.1)
      (PointwiseBanachAlgebra.norm_val_le v.2)).trans hv
  · intro t
    have hc := hf.1 t
    have hd' := hd t
    dsimp only at hc ⊢
    rw [map_add] at hd'
    rw [eh t,map_add _ 1 v.1,map_add _ 1 v.2,map_one,map_add] at hc
    exact ⟨hd',hc⟩
  · cases stationary
    · rfl
    · exact es _ _
  · exact he.symm ▸ et f

end DufetelleMath.MathematicalFinance
