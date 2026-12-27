/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedFluxJetSources

/-! A weak flux jet is determined by its order-zero physical fluxes. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private theorem finiteFluxChain_ext {X : Type} (R : X → X → Prop)
    (hR : ∀ {f u v}, R f u → R f v → u = v)
    (n : ℕ) (u v : Fin (n+1) → X)
    (hu : ∀ d : Fin n, R (u d.castSucc) (u d.succ))
    (hv : ∀ d : Fin n, R (v d.castSucc) (v d.succ))
    (h₀ : u 0 = v 0) : ∀ d, u d = v d := by
  intro d
  induction d using Fin.induction with
  | zero => exact h₀
  | succ i ih => exact hR (hu i) ((congrArg (fun f => R f (v i.succ)) ih).mpr (hv i))

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)

section SingleWeight

variable (heavy : Bool) [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H[" j "]" => (Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) heavy) : Type)
local notation "F[" j "]" => (Lp (H[j] × H[j]) 2 τ : Type)
local notation "R[" j "]" => cirBochnerFluxHasWeakPriceDerivative (ν := ν) (rate := rate)
  (T := T) (j : ℝ) heavy
local notation "X[" n "]" => cirWeakFluxJet (T := T) hν hr heavy n
local notation "C[" n "]" => cirFluxJetCoord (T := T) hν hr heavy n

include hν hr in
/-- The weak tests identify the strong derivative at zero of the price translation orbit. -/
theorem cirBochnerFluxHasWeakPriceDerivative_unique (j : ℤ) {f u v : F[j]}
    (hu : R[j] f u) (hv : R[j] f v) : u = v :=
  (hasDerivAt_cirBochnerFluxPriceOrbit_of_weakDerivative hν hr (j : ℝ) heavy f u hu).unique
    (hasDerivAt_cirBochnerFluxPriceOrbit_of_weakDerivative hν hr (j : ℝ) heavy f v hv)

/-- At either weight, the order-zero physical flux determines every weak price derivative. -/
theorem cirWeakFluxJet_ext_zero (n : ℕ) {u v : X[n]}
    (h : ∀ j, C[n] u 0 j = C[n] v 0 j) : u = v := by
  apply Subtype.ext
  apply Subtype.ext
  funext d
  apply Subtype.ext
  apply Subtype.ext
  funext j
  exact finiteFluxChain_ext (X := F[j]) R[j]
    (cirBochnerFluxHasWeakPriceDerivative_unique hν hr heavy j) n
    (fun i => C[n] u i j) (fun i => C[n] v i j)
    (fun i => cirUniformFluxPriceSpace_localWeakDerivative hν hr heavy n u i j)
    (fun i => cirUniformFluxPriceSpace_localWeakDerivative hν hr heavy n v i j)
    (h j) d

end SingleWeight

variable [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "P[" n "]" => cirPairedFluxJet (T := T) hν hr n
local notation "C[" b "," n "]" => cirFluxJetCoord (T := T) hν hr b n

/-- Agreement of the two physical sources at order zero identifies the full paired jet. -/
theorem cirPairedFluxJet_ext_zero (n : ℕ) {u v : P[n]}
    (h₀ : ∀ j, C[false,n+1] u.val.1 0 j = C[false,n+1] v.val.1 0 j)
    (h₁ : ∀ j, C[true,n] u.val.2 0 j = C[true,n] v.val.2 0 j) : u = v :=
  Subtype.ext (Prod.ext
    (cirWeakFluxJet_ext_zero hν hr false (n+1) (u := u.val.1) (v := v.val.1) h₀)
    (cirWeakFluxJet_ext_zero hν hr true n (u := u.val.2) (v := v.val.2) h₁))

/-- The shared order-zero flux at the heavy weight also determines the extra light derivative. -/
theorem cirPairedFluxJet_ext_heavy_zero (n : ℕ) {u v : P[n]}
    (h : ∀ j, C[true,n] u.val.2 0 j = C[true,n] v.val.2 0 j) : u = v := by
  refine cirPairedFluxJet_ext_zero hν hr n (u := u) (v := v) (fun j => ?_) h
  have eqU := cirTwoWeightFluxPriceSpace_restrict_apply (T := T) hν hr n u 0 j
  have eqV := cirTwoWeightFluxPriceSpace_restrict_apply (T := T) hν hr n v 0 j
  exact eqU.symm.trans ((congrArg (cirBochnerFluxData_restrictHeavy hν hr (j : ℝ)) (h j)).trans eqV)

end DufetelleMath.MathematicalFinance
