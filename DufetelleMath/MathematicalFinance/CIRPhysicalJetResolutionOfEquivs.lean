/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetEquation

/-! From bounded physical diagonal equivalences to paired graph solutions. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate j T : ℝ} [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "F[" w "]" => cirPhysicalJetSource ν rate j T w
local notation "G[" w "]" => cirPhysicalJetTimeGraph ν rate j T w
local notation "Y[" w "]" => cirPhysicalJetDual ν rate j T w

local notation "W[" w "]" => cirPhysicalJetCoefficient ν rate j T w

private noncomputable def ofGraphEquivalences {F₀ F₁ G₀ G₁ Y₀ Y₁ : Type}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    (P : PairedGraphEquation F₀ F₁ G₀ G₁ Y₀ Y₁) (restrict : F₁ → F₀) (matchesAt : G₀ → G₁ → Prop)
    (raw : F₀ → Y₀) (ranked : F₁ → G₀ → Y₁)
    (hRaw : P.raw = raw) (hRanked : P.ranked = ranked)
    (e₀ : G₀ ≃L[ℝ] Y₀) (e₁ : G₁ ≃L[ℝ] Y₁)
    (he₀ : e₀.toContinuousLinearMap = P.light) (he₁ : e₁.toContinuousLinearMap = P.heavy)
    {B₀ B₁ : ℝ} (hb₀ : ‖e₀.symm.toContinuousLinearMap‖ ≤ B₀)
    (hb₁ : ‖e₁.symm.toContinuousLinearMap‖ ≤ B₁)
    (S : F₁ →L[ℝ] G₀ × G₁) (hm : ∀ g, matchesAt (S g).1 (S g).2)
    (hEq : ∀ g, e₀ (S g).1 = raw (restrict g) ∧ e₁ (S g).2 = ranked g (S g).1) :
    PairedGraphResolution P B₀ B₁ restrict matchesAt := by
  refine ⟨S,⟨e₀,he₀⟩,⟨e₁,he₁⟩,cirPhysicalJet_bound_of_equiv e₀ he₀ hb₀,
    cirPhysicalJet_bound_of_equiv e₁ he₁ hb₁,?_,?_,hm⟩
  · intro f g h
    exact (DFunLike.congr_fun he₀ (S g).1).symm.trans ((hEq g).1.trans
      ((congrArg raw h).trans (congrFun hRaw f).symm))
  · intro g
    exact (DFunLike.congr_fun he₁ (S g).2).symm.trans
      ((hEq g).2.trans (congrFun (congrFun hRanked g) (S g).1).symm)

set_option maxHeartbeats 420000 in
/-- The order-zero pair solves the physical equations, including the projected light load. -/
noncomputable def cirPhysicalJetResolutionOfEquivs (hν : 1 < ν) (hr : 0 < rate)
    (P : CIRPhysicalJetEquation ν rate j T) (L₀ : W[false]) (a D c L₁ σ : W[true])
    (hRaw : P.raw = cirPhysicalJetLightLoad hν hr j L₀)
    (hRanked : P.ranked = cirPhysicalJetHeavyLoad hν hr j a D c L₁ σ)
    (e₀ : G[false] ≃L[ℝ] Y[false]) (e₁ : G[true] ≃L[ℝ] Y[true])
    (he₀ : e₀.toContinuousLinearMap = P.light) (he₁ : e₁.toContinuousLinearMap = P.heavy)
    {B₀ B₁ : ℝ} (hb₀ : ‖e₀.symm.toContinuousLinearMap‖ ≤ B₀)
    (hb₁ : ‖e₁.symm.toContinuousLinearMap‖ ≤ B₁)
    (hm : ∀ f : F[true], let u := cirPhysicalPairedSolveMap hν hr j L₀ a D c L₁ σ e₀ e₁ f
      cirPhysicalJetMatches hν hr j u.1 u.2) :
    CIRPhysicalJetResolution hν hr P B₀ B₁ :=
  @ofGraphEquivalences F[false] F[true] G[false] G[true] Y[false] Y[true]
    _ _ _ _ _ _ _ _ _ _ P (cirBochnerFluxData_restrictHeavy hν hr j)
    (cirPhysicalJetMatches hν hr j) (cirPhysicalJetLightLoad hν hr j L₀)
    (cirPhysicalJetHeavyLoad hν hr j a D c L₁ σ) hRaw hRanked e₀ e₁ he₀ he₁ B₀ B₁ hb₀ hb₁
    (cirPhysicalPairedSolveMap hν hr j L₀ a D c L₁ σ e₀ e₁) hm
    (cirPhysicalPairedSolve_equations hν hr j L₀ a D c L₁ σ e₀ e₁)

end DufetelleMath.MathematicalFinance
