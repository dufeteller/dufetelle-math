/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedDenominatorBounds
import DufetelleMath.MathematicalFinance.CIRMarkedRelativeExpansion
import DufetelleMath.MathematicalFinance.CIRMarkedMomentReconstruction

/-! Expansion of the variance quotient from the three physical moment observations. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

variable {X Y Z Ω κ : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (ν rate T : ℝ)
  (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
  (δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
  (D : @PointwiseBanachAlgebraData Y Ω δ.1 δ.2)

local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)

variable (k₀ : κ) (p : ∀ j : ℤ, Icc (0 : ℝ) T → κ → Y → W[j])
  (a b : ∀ j : ℤ, Icc (0 : ℝ) T → κ → X → W[j])
  (v : ∀ j : ℤ, Icc (0 : ℝ) T → X → Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) false))
  (e : Z → Icc (0 : ℝ) T → ℝ × ℝ → ℝ) (K J M R : ℝ)

/-- The three moments, their observations, and their use in the same analytic
quotient. The last bound is uniform whenever the four constants are uniform. -/
def HasCIRMarkedExpansionTraces : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ (P Q : X →L[ℝ] Y) (L : Z →L[ℝ] Y) (B : Z →L[ℝ] X →L[ℝ] Y),
    ‖P‖ ≤ K ∧ ‖Q‖ ≤ J ∧ ‖L‖ ≤ M*R ∧ ‖B‖ ≤ M ∧
    (∀ x j t k, p j t k (P x) = a j t k x) ∧ (∀ x j t k, p j t k (Q x) = b j t k x) ∧
    (∀ z x j t, ∀ᵐ r : ℝ ∂volume, p j t k₀ (L z + B z x) r =
      ∫ y, (rate*y/ν)*e z t (r,y)*(1 + v j t x (r,y)) ∂gammaMeasure ν rate) ∧
    HasCIRMarkedRelativeExpansion D P Q L B ∧
    ∀ x z, (D.bound : ℝ) * (J*‖x‖ + M*‖z‖*(R + ‖x‖)) ≤ 1/2 → ∀ t,
      1/2 ≤ 1 + D.eval (Q x + (L z + B z x)) t ∧
        1 + D.eval (Q x + (L z + B z x)) t ≤ 3/2

/-- Apply analytic composition to the operators determined by the observations. -/
theorem hasCIRMarkedExpansionTraces [hc : letI := δ.1; CompleteSpace Y] [Nonempty Ω]
    (ha : HasBoundedLinearMomentTraces σ δ p a K)
    (hb : HasBoundedLinearMomentTraces σ δ p b J)
    (hm : HasCIRMarkedMoment ν rate T σ δ (fun j t => p j t k₀) v e M R) :
    HasCIRMarkedExpansionTraces ν rate T σ δ D k₀ p a b v e K J M R := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  refine ha.elim fun P hP => hb.elim fun Q hQ => hm.elim fun L hL => hL.elim fun B hB => ?_
  exact ⟨P,Q,L,B,hP.1,hQ.1,hB.1,hB.2.1,hP.2,hQ.2,hB.2.2.2,
    hasCIRMarkedRelativeExpansion D P Q L B,
    cirMarkedDenominator_bounds D Q L B hQ.1 hB.1 hB.2.1⟩

end DufetelleMath.MathematicalFinance
