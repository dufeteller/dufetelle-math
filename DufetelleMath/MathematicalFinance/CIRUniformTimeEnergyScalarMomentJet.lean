/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformGammaMomentTraceAssembly
import DufetelleMath.MathematicalFinance.CIRTimeEnergyScalarMomentJet
import DufetelleMath.MathematicalFinance.CIRTimeFactorMomentCenters

/-! Uniform compatibility of the original-gamma moment jet across price weights. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirUniformMomentJetGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirUniformMomentJetSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T) (heavy : Bool)
  [localFinite : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "S[" j "]" => @cirClosedEnergyGraph_component ν rate μ[j] (localFinite j) 0
local notation "G[" j "]" => timeContinuousImageGraph hT.le S[j]
local notation "H[" j "]" => (Lp ℝ 2 (μ[j]) : Type)
local notation "W[" j "]" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos

/-- At every localization center the scalar moment graph represents the same
physical trace, with a bound independent of the center. -/
theorem exists_cirUniformTimeEnergyScalarMomentJet (s : ℕ) {ψ ψx : ℝ → ℝ}
    (hψS : ContDiff ℝ ∞ ψ) (hψ : MemLp ψ 2 γ) (hψx : MemLp ψx 2 γ)
    (hMatch : ∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y)
    (u : ∀ j : ℤ, Fin (s+1) → G[j])
    {B : ℝ} (hB : 0 ≤ B) (hNorm : ∀ j k, ‖u j k‖ ≤ B)
    (hWeak : ∀ (j : ℤ) (i : Fin s) (test : cirInteriorTests),
      (cirPriceValueTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.succ).val.2 =
        (cirPriceWeakDerivativeTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.castSucc).val.2)
    (hPivot : ∀ (j k : ℤ) (t : Θ),
      cirEnergyPivot_changeCenter ν₀ hr heavy j k ((u j 0).val.1 t) = (u k 0).val.1 t) :
    let A := Real.sqrt (∫ y, (ψ y)^2 ∂γ)
    let D := Real.sqrt (∫ y, (ψx y)^2 ∂γ)
    ∃ U : cirUniformScalarPriceTimeSpace hT.le s,
      ‖U‖ ≤ max (A*B) ((s+2 : ℝ)*(max A D*B)) ∧
      ∀ j t (k : Fin (s+1)), ((U.val j).val.1 t).val k =
        cirPivotFactorPairing hν hr (j : ℝ) heavy hψ ((u j k).val.1 t) := by
  intro A D
  let J (j : ℤ) := weightedScalarPriceTimeJet (hw j) (hp j) hT.le s
  let P (j : ℤ) : H[j] →L[ℝ] W[j] := cirPivotFactorPairing hν hr (j : ℝ) heavy hψ
  let K := max (A*B) ((s+2 : ℝ)*(max A D*B))
  have hLocal (j : ℤ) : ∃ U : J j, ‖U‖ ≤ K ∧
      ∀ t (k : Fin (s+1)), (U.val.1 t).val k = P j ((u j k).val.1 t) := by
    have hl := @exists_cirTimeEnergyScalarMomentJet ν rate T hν hr (j : ℝ) heavy (localFinite j)
      hT s ψ ψx hψS hψ hψx hMatch (u j) B hB (hNorm j) (hWeak j)
    exact ⟨hl.choose,hl.choose_spec.1,hl.choose_spec.2.1⟩
  let m (j : ℤ) := (hLocal j).choose
  have hn (j : ℤ) : ‖m j‖ ≤ K := (hLocal j).choose_spec.1
  have hValues (j : ℤ) (t : Θ) (i : Fin (s+1)) :
      ((m j).val.1 t).val i = P j ((u j i).val.1 t) := (hLocal j).choose_spec.2 t i
  let v (j : ℤ) (t : Θ) : H[j] := (u j 0).val.1 t
  have hK : 0 ≤ K := (norm_nonneg (m 0)).trans (hn 0)
  have hAssembly := exists_cirUniformGammaMomentTraceAssembly hν hr hT.le heavy s hψ v hPivot m hK hn
    (fun j t => hValues j t 0)
  let U := hAssembly.choose
  have hU : ∀ j : ℤ, U.val j = m j := hAssembly.choose_spec.2
  refine ⟨U,hAssembly.choose_spec.1,fun j t k => ?_⟩
  have hTrace : ((U.val j).val.1 t).val k = ((m j).val.1 t).val k :=
    congrArg (fun z : J j => (z.val.1 t).val k) (hU j)
  exact hTrace.trans (hValues j t k)

end DufetelleMath.MathematicalFinance
