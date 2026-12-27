/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointBochnerFluxWeakTests
import DufetelleMath.MathematicalFinance.CIRUniformFluxPriceSpace

/-! Reconstruction of a uniformly local weak jet of physical normalized flux pairs. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "ν₀" => zero_lt_one.trans hν
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H[" i "]" => (Lp ℝ 2 (cirEnergyMeasure ν rate (i : ℝ) heavy) : Type)
local notation "F[" i "]" => (Lp (H[i] × H[i]) 2 τ : Type)
local notation "U" => cirUniformFluxDataFamily (T := T) ν₀ hr heavy
local notation "P[" n "]" => cirUniformFluxPriceSpace (T := T) ν₀ hr heavy n
local notation "A" => cirBochnerFluxData_changeCenter (T := T) ν₀ hr heavy
local notation "E" => cirUniformFluxValueTest (T := T) ν₀ hr heavy
local notation "D" => cirUniformFluxWeakDerivativeTest (T := T) ν₀ hr heavy

/-- The two physical derivative identities imply the Bochner tests on each band. -/
theorem cirUniformFluxTests_of_localWeakDerivative (i : ℤ) (u v : U)
    (h : cirBochnerFluxHasWeakPriceDerivative (i : ℝ) heavy (u.val i) (v.val i))
    (vert : Bool) (φ : cirInteriorTests) : E (i,vert,φ) v = D (i,vert,φ) u := by
  let C : (H[i] × H[i]) →L[ℝ] H[i] :=
    if vert then ContinuousLinearMap.snd ℝ _ _ else ContinuousLinearMap.fst ℝ _ _
  let L := (cirFluxWeakTest hν hr (i : ℝ) heavy φ).comp C
  let M := (cirFluxNegativePriceTest hν hr (i : ℝ) heavy φ).comp C
  have hh : ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative (i : ℝ) heavy (C (u.val i t)) (C (v.val i t)) := by
    cases vert
    · exact h.mono fun _ ht => ht.1
    · exact h.mono fun _ ht => ht.2
  have he : L.compLpL 2 τ (v.val i) = M.compLpL 2 τ (u.val i) := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (v.val i),M.coeFn_compLpL (u.val i),hh] with t hl hm ht
    have e : L (v.val i t) = M (u.val i t) :=
      (cirFluxWeakTest_apply hν hr (i : ℝ) heavy (C (v.val i t)) φ).trans
        ((ht φ).trans (cirFluxNegativePriceTest_apply hν hr (i : ℝ) heavy (C (u.val i t)) φ).symm)
    exact hl.trans (e.trans hm.symm)
  exact he

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)] in
/-- Every compatible family at one derivative order has an exact realization
in the uniformly local flux space with the same bound. -/
theorem exists_cirUniformFluxDataFamily_of_bound (f : ∀ i : ℤ, F[i]) {B : ℝ}
    (hB : ∀ i, ‖f i‖ ≤ B) (hCenter : ∀ i j, A i j (f i) = f j) :
    ∃ u : U, ‖u‖ ≤ B ∧ ∀ i, u.val i = f i :=
  exists_uniformCompatibleFamily_of_bound A f ((norm_nonneg _).trans (hB 0)) hB hCenter

private abbrev fluxPackageOfComplete {ι X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) {a b : ι → X →L[ℝ] Y} (J : WeakFiniteJetPackage n a b)
    (_ : CompleteSpace J.carrier) := J

private noncomputable abbrev localFluxJet (n : ℕ) :=
  @fluxPackageOfComplete (ℤ × Bool × cirInteriorTests) (U : Type) (Lp ℝ 2 τ)
    (U).normedAddCommGroup (U).normedSpace _ _ n E D _
    (completeSpace_cirUniformFluxPriceSpace (T := T) ν₀ hr heavy n)

/-- The uniformly bounded compatible band data with their local weak derivative
chain form a physical normalized flux jet with no loss in the uniform budget. -/
theorem exists_cirUniformFluxPriceSpace_of_bound (n : ℕ)
    (f : ∀ i : ℤ, Fin (n+1) → F[i]) {B : ℝ} (hB : ∀ i d, ‖f i d‖ ≤ B)
    (hCenter : ∀ i j d, A i j (f i d) = f j d)
    (hWeak : ∀ (i : ℤ) (d : Fin n), cirBochnerFluxHasWeakPriceDerivative (i : ℝ) heavy
      (f i d.castSucc) (f i d.succ)) :
    ∃ u : P[n], ‖u‖ ≤ B ∧ ∀ i d, (u.val d).val i = f i d := by
  have h (d : Fin (n+1)) := exists_cirUniformFluxDataFamily_of_bound hν hr heavy
    (fun i => f i d) (fun i => hB i d) (fun i j => hCenter i j d)
  let v (d : Fin (n+1)) : U := (h d).choose
  have hv (d : Fin (n+1)) : ‖v d‖ ≤ B := (h d).choose_spec.1
  have he (d : Fin (n+1)) (i : ℤ) : (v d).val i = f i d := (h d).choose_spec.2 i
  have ht (d : Fin n) (p : ℤ × Bool × cirInteriorTests) : E p (v d.succ) = D p (v d.castSucc) := by
    obtain ⟨i,vert,φ⟩ := p
    refine cirUniformFluxTests_of_localWeakDerivative hν hr heavy i (v d.castSucc) (v d.succ) ?_ vert φ
    exact Eq.mpr (congrArg₂ (cirBochnerFluxHasWeakPriceDerivative (i : ℝ) heavy)
      (he d.castSucc i) (he d.succ i)) (hWeak i d)
  have h₀ := (norm_nonneg _).trans (hB 0 0)
  have hU := (localFluxJet (T := T) hν hr heavy n).assemble v h₀ hv ht
  exact ⟨hU.choose,hU.choose_spec.1,fun i d =>
    (congrArg (fun w : U => w.val i) (hU.choose_spec.2 d)).trans (he d i)⟩

end DufetelleMath.MathematicalFinance
