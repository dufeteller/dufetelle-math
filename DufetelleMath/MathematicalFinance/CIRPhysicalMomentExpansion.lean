/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalMomentCoordinates
import DufetelleMath.MathematicalFinance.CIRRelativeMomentExpansion
import DufetelleMath.MathematicalFinance.CIRScalarPriceTimeAlgebra

/-! Joint expansion in the market and the native two-weight physical state. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {X Y Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : PointwiseBanachAlgebraData Y Ω)
    [CompleteSpace Y]

/-- An operator budget controls each relative moment pointwise.
The smallness condition on the state does not truncate the values. -/
theorem cirRelativeMoment_bounds (P : X →L[ℝ] Y) {K : ℝ} (hP : ‖P‖ ≤ K)
    {x : X} (hx : (D.bound : ℝ) * K * ‖x‖ ≤ 1/2) (t : Ω) :
    1/2 ≤ 1 + D.eval (P x) t ∧ 1 + D.eval (P x) t ≤ 3/2 := by
  let f := PointwiseBanachAlgebra.evalAlgHom (D := D) t
  let z := PointwiseBanachAlgebra.ofBaseCLM D (P x)
  have he : |D.eval (P x) t| ≤ (D.bound : ℝ) * ‖P x‖ := norm_algHom_apply_le f z
  have hn := (P.le_opNorm x).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg x))
  rw [mul_assoc] at hx
  have h := abs_le.mp (he.trans ((mul_le_mul_of_nonneg_left hn D.bound.coe_nonneg).trans hx))
  constructor <;> linarith [h.1,h.2]

end DufetelleMath.MathematicalFinance.BanachLSV

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

private def momentExpansionProperty {X Y Ω ι Θ κ : Type} {W : ι → Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (D : @PointwiseBanachAlgebraData Y Ω δ.1 δ.2)
    (p : ∀ j, Θ → κ → Y → W j) (a b : ∀ j, Θ → κ → X → W j) (K L : ℝ) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ P Q : X →L[ℝ] Y, ‖P‖ ≤ K ∧ ‖Q‖ ≤ L ∧
    (∀ x j t k, p j t k (P x) = a j t k x) ∧ (∀ x j t k, p j t k (Q x) = b j t k x) ∧
    HasCIRRelativeMomentExpansion D P Q ∧
    ∀ x : X, (D.bound : ℝ) * max K L * ‖x‖ ≤ 1/2 → ∀ t : Ω,
      (1/2 ≤ 1 + D.eval (P x) t ∧ 1 + D.eval (P x) t ≤ 3/2) ∧
      (1/2 ≤ 1 + D.eval (Q x) t ∧ 1 + D.eval (Q x) t ≤ 3/2)

private theorem momentExpansionOfTraces {X Y Ω ι Θ κ : Type} {W : ι → Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (D : @PointwiseBanachAlgebraData Y Ω δ.1 δ.2) [hc : letI := δ.1; CompleteSpace Y] [Nonempty Ω]
    (p : ∀ j, Θ → κ → Y → W j) (a b : ∀ j, Θ → κ → X → W j) (K L : ℝ)
    (ha : HasBoundedLinearMomentTraces σ δ p a K)
    (hb : HasBoundedLinearMomentTraces σ δ p b L) :
    momentExpansionProperty σ δ D p a b K L := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  obtain ⟨P,hP,ep⟩ := ha
  obtain ⟨Q,hQ,eq⟩ := hb
  exact ⟨P,Q,hP,hQ,ep,eq,hasCIRRelativeMomentExpansion D P Q,fun x hx t =>
    ⟨cirRelativeMoment_bounds D P (hP.trans (le_max_left K L)) hx t,
     cirRelativeMoment_bounds D Q (hQ.trans (le_max_right K L)) hx t⟩⟩

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "γ" => gammaMeasure ν rate
local notation "X[" n "]" => cirPairedEnergyJet hν hr hT.le n
local notation "N[" n "]" => cirPairedEnergyJetStructure hν hr hT.le n
local notation "Y[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "Θ" => Icc (0 : ℝ) T
local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "V[" n "," j "," t "," k "," u "]" =>
  (cirEnergyJetCoord hν hr hT.le false (n+1) k j (u).val.1).val.1 t
local notation "M[" j "," h "]" => cirPivotFactorPairing hν hr (j : ℝ) false h

private def stateExpansionTest (n : ℕ) (hs : 2 ≤ n+1) :=
  @momentExpansionProperty _ _ (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    N[n] (cirScalarMomentStructure hT n)
    (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)

private def expansionAtProfiles (n : ℕ) (hs : 2 ≤ n+1) {ψ φ : ℝ → ℝ}
    (hψ : MemLp ψ 2 γ) (hφ : MemLp φ 2 γ) (K L : ℝ) : Prop :=
  stateExpansionTest hν hr hT n hs
    (cirPairedMomentTrace hν hr hT n hψ)
    (cirPairedMomentTrace hν hr hT n hφ) K L

/-- The state moments are taken against 1 and m, on the full weak jet. -/
def HasCIRPhysicalMomentExpansion (n : ℕ) (hs : 2 ≤ n+1) : Prop :=
  expansionAtProfiles hν hr hT n hs (cirRelativeMarginalScalarMomentProfiles hν hr).1
    (cirRelativeFactorScalarMomentProfiles hν hr).1
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)

set_option linter.defProp false in
private noncomputable def liftPhysicalExpansion (n : ℕ) (hs : 2 ≤ n+1) :=
  @momentExpansionOfTraces _ _ (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    N[n] (cirScalarMomentStructure hT n)
    (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs)
    (completeSpace_cirUniformScalarPriceTimeSpace hT.le (n+1)) ⟨⟨⟨0,le_rfl,hT.le⟩,0⟩⟩
    (cirScalarMomentRead hT n)

/-- The analytic relative price and covariance profiles on market × state have
linear parts h + πu − π(mu) and half of it. One ball suffices for positivity,
the quadratic remainder and the difference estimate in the scalar algebra. -/
theorem cirPairedEnergyJet_relativeExpansion (n : ℕ) (hs : 2 ≤ n+1) :
    HasCIRPhysicalMomentExpansion hν hr hT n hs := by
  have lift := liftPhysicalExpansion hν hr hT n hs
    (cirPairedMomentTrace hν hr hT n (cirRelativeMarginalScalarMomentProfiles hν hr).1)
    (cirPairedMomentTrace hν hr hT n (cirRelativeFactorScalarMomentProfiles hν hr).1)
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
  have first := cirPairedEnergyJet_marginalMoment hν hr hT n
  have second := cirPairedEnergyJet_factorMoment hν hr hT n
  -- Apply the proved implication with the two witnesses. The native normed
  -- structures are definitionally equal, as checked by the kernel below.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp2 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `first) (← Lean.Meta.getFVarFromUserName `second)
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ app _ _) => throwError "Incompatible input at argument {app.getAppNumArgs}"
      | .error (.funExpected _ _ _) => throwError "Expected a function"
      | .error (.other msg) => throwError "{msg}"
      | .error .deterministicTimeout => throwError "Kernel conversion timed out"
      | .error .deepRecursion => throwError "Deep conversion"
      | .error _ => throwError "The trace application is ill-typed"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The analytic expansion does not have the requested type"
    return proof

end DufetelleMath.MathematicalFinance
