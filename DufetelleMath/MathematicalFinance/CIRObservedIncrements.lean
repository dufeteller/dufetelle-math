/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRAnalyticSourcePair
import DufetelleMath.MathematicalFinance.CIRObservedMarketProperty

/-! Identifying the analytic increments through scalar moment observations. -/

open Metric
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

variable {X Z Ω ι Θ κ : Type} {W : ι → Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : PointwiseBanachAlgebraData Z Ω) (p : ∀ j, Θ → κ → Z → W j)
    (a b : ∀ j, Θ → κ → X → W j)

/-- Every calibrated profile based on the observed physical moments
uses these two increments. -/
def MatchesCIRObservedIncrements (m : Ω → ℝ) (x : X) (v : Z × Z) : Prop :=
  ∀ l k w y : Z, (∀ j t i, p j t i l = a j t i x) →
    (∀ j t i, p j t i k = b j t i x) →
    IsCIRRelativeCalibration m (D.eval l) (D.eval k) (D.eval w) (D.eval y) →
    (w,y) = v

local notation "A" => PointwiseBanachAlgebra D
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)
local notation "J" => (PointwiseBanachAlgebra.toBaseCLM D).prodMap (PointwiseBanachAlgebra.toBaseCLM D)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem matchesCIRObservedIncrements_of_positive (P Q : X →L[ℝ] Z)
    (ep : ∀ x j t i, p j t i (P x) = a j t i x) (eq : ∀ x j t i, p j t i (Q x) = b j t i x)
    (hinj : ∀ l k, (∀ j t i, p j t i l = p j t i k) → l = k)
    (h : A) (m : Ω → ℝ) (eh : ∀ t, ev t h = m t) (x : X) (z : A × A)
    (hz : IsCIRPositivePair D ((PointwiseBanachAlgebra.ofBaseCLM D).comp P)
      ((PointwiseBanachAlgebra.ofBaseCLM D).comp Q) h x z) :
    MatchesCIRObservedIncrements D p a b m x (J z) := by
  intro l k w y el ek hc
  have hl := hinj l (P x) (fun j t i => (el j t i).trans (ep x j t i).symm)
  have hk := hinj k (Q x) (fun j t i => (ek j t i).trans (eq x j t i).symm)
  subst l k
  have he (t : Ω) : D.eval w t = D.eval (J z).1 t ∧ D.eval y t = D.eval (J z).2 t := by
    have hv := hz t
    have ht := (hc t).2.2.2
    dsimp only at hv
    rw [eh t,map_add,map_add,map_one] at hv
    exact ⟨add_left_cancel (ht.2.1.trans hv.2.1.symm),add_left_cancel (ht.2.2.trans hv.2.2.symm)⟩
  exact Prod.ext (D.inj (funext fun t => (he t).1)) (D.inj (funext fun t => (he t).2))

end DufetelleMath.MathematicalFinance
