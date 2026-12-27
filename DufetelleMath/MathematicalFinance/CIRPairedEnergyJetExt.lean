/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeakEnergyJetAssembly
import DufetelleMath.MathematicalFinance.CIRTwoWeightTimeEnergyPriceSpace

/-! Extensionality of the physical time-energy price jet. -/

open MeasureTheory Set

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 120000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private theorem pairedJetExt {A B : Type} {S : A × B → Prop} (u v : Subtype S)
    (hu : u.val.1 = v.val.1) (hv : u.val.2 = v.val.2) : u = v :=
  Subtype.ext (Prod.ext hu hv)

private abbrev jetOfCompletePred (X : Type) (S : X → Prop) (U : UniformSpace (Subtype S))
    (_ : @CompleteSpace (Subtype S) U) := S

section
variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

theorem cirWeakEnergyJet_ext (n : ℕ) {u v : cirWeakEnergyJet hν hr hT heavy n}
    (h : ∀ (i : Fin (n+1)) (j : ℤ), cirEnergyJetCoord hν hr hT heavy n i j u =
       cirEnergyJetCoord hν hr hT heavy n i j v) : u = v := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply Subtype.ext
  apply Subtype.ext
  exact funext (h i)

end

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

private noncomputable abbrev pairedJetPred (n : ℕ) :
    cirWeakEnergyJet hν hr hT false (n+1) × cirWeakEnergyJet hν hr hT true n → Prop :=
  jetOfCompletePred _ _ _ (completeSpace_cirTwoWeightTimeEnergyPriceSpace hν hr hT n)

noncomputable abbrev cirPairedEnergyJet (n : ℕ) : Type :=
  Subtype (pairedJetPred hν hr hT n)

/-- The inherited maximum norm on the common physical state. -/
noncomputable abbrev cirPairedEnergyJetNorm (n : ℕ) (u : cirPairedEnergyJet hν hr hT n) : ℝ :=
  max (cirEnergyJetNorm hν hr hT false (n+1) u.val.1) (cirEnergyJetNorm hν hr hT true n u.val.2)

/-- The energy and trace coordinates at each band and each order determine a two-weight state. -/
theorem cirTwoWeightTimeEnergyPriceSpace_ext (n : ℕ) {u v : cirPairedEnergyJet hν hr hT n}
    (h₀ : ∀ (i : Fin ((n+1)+1)) (j : ℤ), cirEnergyJetCoord hν hr hT false (n+1) i j u.val.1 =
       cirEnergyJetCoord hν hr hT false (n+1) i j v.val.1)
    (h₁ : ∀ (i : Fin (n+1)) (j : ℤ), cirEnergyJetCoord hν hr hT true n i j u.val.2 =
       cirEnergyJetCoord hν hr hT true n i j v.val.2) : u = v := by
  exact pairedJetExt u v
    (cirWeakEnergyJet_ext hν hr hT false (n+1)
    (u := u.val.1) (v := v.val.1) h₀)
    (cirWeakEnergyJet_ext hν hr hT true n (u := u.val.2) (v := v.val.2) h₁)

end DufetelleMath.MathematicalFinance
