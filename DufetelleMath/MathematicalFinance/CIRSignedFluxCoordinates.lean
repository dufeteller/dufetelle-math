/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedFluxJetSources

/-! Band and time representatives of a signed sum of paired weak fluxes. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private theorem coeSignedSum {X : Type} [NormedAddCommGroup X] {τ : Measure ℝ}
    (f a b c d : Lp X 2 τ) (h : f = -(a + (b + c) + d)) :
    ∀ᵐ t ∂τ, f t = -(a t + (b t + c t) + d t) := by
  subst f
  filter_upwards [Lp.coeFn_neg (a+(b+c)+d),Lp.coeFn_add (a+(b+c)) d,
    Lp.coeFn_add a (b+c),Lp.coeFn_add b c] with t hn h₁ h₂ h₃
  rw [hn,Pi.neg_apply,h₁,Pi.add_apply,h₂,Pi.add_apply,h₃,Pi.add_apply]

private def signedSum {X : Type} [NormedAddCommGroup X] (a b c d : X) : X :=
  -(a + (b + c) + d)

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "G" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n
local notation "F[" U "," j "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 j

/-- Decomposition in the original two-weight source space. -/
def IsCIRSignedFluxSum (f center pure product rank : J) : Prop :=
  f = @signedSum J (G).1 center pure product rank

/-- All four terms of the signed load can be read together almost everywhere. -/
theorem IsCIRSignedFluxSum.light_ae {f a b c d : J}
    (h : IsCIRSignedFluxSum hν hr n f a b c d) (j : ℤ) :
    ∀ᵐ t ∂τ, F[f,j] t = -(F[a,j] t + (F[b,j] t + F[c,j] t) + F[d,j] t) := by
  exact coeSignedSum F[f,j] F[a,j] F[b,j] F[c,j] F[d,j] (congrArg (fun y : J => F[y,j]) h)

end DufetelleMath.MathematicalFinance
