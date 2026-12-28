/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFluxInitialIntervalTestExtension
import Foundations.Analysis.WeakFiniteJetGraphMap
import DufetelleMath.MathematicalFinance.CIRUniformFluxInitialIntervalExtension

/-! Lift zero time extension to bounded linear maps on all normalized flux jets. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

private noncomputable def contractiveJetMap {ι E E' F F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {value derivTest : ι → E →L[ℝ] F} {value' derivTest' : ι → E' →L[ℝ] F'}
    (n : ℕ) (L : E →L[ℝ] E') (B : ι → F →L[ℝ] F')
    (hv : ∀ φ u, value' φ (L u) = B φ (value φ u))
    (hd : ∀ φ u, derivTest' φ (L u) = B φ (derivTest φ u))
    (hL : ‖L‖ ≤ 1)
    {J : Type} {W : J → Type} {W' : J → Type}
    (p : ∀ j, E → W j) (q : ∀ j, E' → W' j) (f : ∀ j, W j → W' j)
    (hf : ∀ u j, q j (L u) = f j (p j u)) :
    {M : weakFiniteJetGraph n value derivTest →L[ℝ] weakFiniteJetGraph n value' derivTest' //
      (∀ u, ‖M u‖ ≤ ‖u‖) ∧
      ∀ u (k : Fin (n+1)) j, q j ((M u).val.val k) = f j (p j (u.val.val k))} :=
  ⟨weakFiniteJetGraphMap n L B hv hd, fun u =>
    ((weakFiniteJetGraphMap n L B hv hd).le_of_opNorm_le
    ((norm_weakFiniteJetGraphMap_le n L B hv hd).trans hL) u).trans_eq (one_mul _),
    fun u k j => hf (u.val.val k) j⟩

variable {ν rate t T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (heavy : Bool) (htT : t ≤ T)

local notation "H[" j "]" => (Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) heavy) : Type)
local notation "F[" s "," j "]" => (Lp (H[j] × H[j]) 2 (volume.restrict (Ioc 0 s)) : Type)
local notation "K[" s "]" => cirUniformFluxDataFamily (T := s) hν hr heavy

variable [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "A" => cirUniformFluxDataFamily_initialIntervalExtensionMap hν hr heavy htT

private noncomputable def fluxJetExtension (n : ℕ) :=
  @contractiveJetMap (ℤ × Bool × cirInteriorTests) (K[t] : Type) (K[T] : Type)
    (Lp ℝ 2 (volume.restrict (Ioc 0 t))) (Lp ℝ 2 (volume.restrict (Ioc 0 T)))
    (K[t]).normedAddCommGroup (K[t]).normedSpace (K[T]).normedAddCommGroup (K[T]).normedSpace _ _ _ _
    (cirUniformFluxValueTest (T := t) hν hr heavy) (cirUniformFluxWeakDerivativeTest (T := t) hν hr heavy)
    (cirUniformFluxValueTest (T := T) hν hr heavy) (cirUniformFluxWeakDerivativeTest (T := T) hν hr heavy)
    n A (fun _ => (initialIntervalLpExtensionMap (E := ℝ) htT).toContinuousLinearMap)
    (fun p u => cirUniformFluxValueTest_initialIntervalExtension hν hr heavy htT u (A u)
      (cirUniformFluxDataFamily_initialIntervalExtensionMap_apply hν hr heavy htT u) p)
    (fun p u => cirUniformFluxWeakDerivativeTest_initialIntervalExtension hν hr heavy htT u (A u)
      (cirUniformFluxDataFamily_initialIntervalExtensionMap_apply hν hr heavy htT u) p)
    (norm_cirUniformFluxDataFamily_initialIntervalExtensionMap_le hν hr heavy htT)
    ℤ (fun j => F[t,j]) (fun j => F[T,j])
    (fun j u => u.val.val j) (fun j u => u.val.val j)
    (fun _ x => initialIntervalLpExtensionMap htT x)
    (fun u j => cirUniformFluxDataFamily_initialIntervalExtensionMap_apply hν hr heavy htT u j)

/-- Initial extension by zero is linear on the finite weak price jet of the flux. -/
noncomputable def cirUniformFluxPriceSpace_initialIntervalExtensionMap (n : ℕ) :=
  (fluxJetExtension hν hr heavy htT n).val

set_option linter.defProp false in
/-- Every weak price derivative is extended at every center by the same Bochner operation. -/
noncomputable def cirUniformFluxPriceSpace_initialIntervalExtensionMap_apply (n : ℕ) :=
  (fluxJetExtension hν hr heavy htT n).prop.2

set_option linter.defProp false in
/-- The extension does not increase the norm of the reinforced flux data at a fixed weight. -/
noncomputable def norm_cirUniformFluxPriceSpace_initialIntervalExtensionMap_apply_le (n : ℕ) :=
  (fluxJetExtension hν hr heavy htT n).prop.1

end DufetelleMath.MathematicalFinance
