/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSignedFluxCoordinates
import DufetelleMath.MathematicalFinance.CIRPerturbedFluxCoordinates

/-! Separating the reference currents from the perturbation on a light band. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private def sumInputs {X : Type}
    (σ : Σ M : NormedAddCommGroup X, @NormedSpace ℝ X _ M.toSeminormedAddCommGroup)
    (f g : X) : X :=
  letI := σ.1
  f + g

private theorem removeExtra {X : Type} [NormedAddCommGroup X] (a b c d e f : X)
    (h : f = -(a + (b+c) + d + e)) : f + e = -(a + (b+c) + d) := by
  rw [h,neg_add]
  abel

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "G" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n
local notation "F[" U "," j "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 j

/-- The extra correction enters with the same negative sign as the original load. -/
noncomputable def cirSumInputs (f g : J) : J := @sumInputs J G f g

theorem IsCIRPerturbedFluxSum.remove {f a b c d e : J}
    (h : IsCIRPerturbedFluxSum hν hr n f a b c d e) :
    IsCIRSignedFluxSum hν hr n (cirSumInputs hν hr n f e) a b c d :=
  @removeExtra J (G).1 a b c d e f h

theorem cirSumInputs_light_ae (f e : J) (j : ℤ) :
    ∀ᵐ t ∂τ, F[cirSumInputs hν hr n f e,j] t = F[f,j] t + F[e,j] t :=
  Lp.coeFn_add F[f,j] F[e,j]

end DufetelleMath.MathematicalFinance
