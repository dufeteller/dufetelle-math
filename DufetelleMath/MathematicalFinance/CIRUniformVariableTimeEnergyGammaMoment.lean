/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformGammaMomentTraceAssemblyVariable
import DufetelleMath.MathematicalFinance.CIRVariableGammaScalarMomentJet

/-! Time-varying original-gamma moments in the uniform physical time-energy price space. -/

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

noncomputable local instance cirVariableMomentPhysicalStateGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirVariableMomentPhysicalStateGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

local notation "A" => (Lp ℝ 2 γ : Type)

/-- A time-varying gamma profile produces the same compatible uniform scalar jet at all price centers. -/
theorem exists_cirUniformVariableTimeEnergyGammaMoment (s : ℕ)
    (a : C(Θ,A)) (b bx : Lp A ⊤ τ)
    (ha : (fun t => a (clampTimeInterval hT.le t)) =ᵐ[τ] b)
    (hSmooth : ∀ᵐ t ∂τ, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ b t =ᵐ[γ] ψ)
    (hMatch : ∀ᵐ t ∂τ, ∀ᵐ y ∂γ, bx t y*Real.sqrt (rate*y/ν) = b t y)
    (u : ∀ j : ℤ, Fin (s+1) → G[j]) {B : ℝ} (hB : 0 ≤ B)
    (hNorm : ∀ j k, ‖u j k‖ ≤ B)
    (hWeak : ∀ (j : ℤ) (i : Fin s) (test : cirInteriorTests),
      (cirPriceValueTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.succ).val.2 =
        (cirPriceWeakDerivativeTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.castSucc).val.2)
    (hPivot : ∀ (j k : ℤ) (t : Θ),
      cirEnergyPivot_changeCenter ν₀ hr heavy j k ((u j 0).val.1 t) = (u k 0).val.1 t) :
    ∃ U : cirUniformScalarPriceTimeSpace hT.le s,
      ‖U‖ ≤ max (‖a‖*B) ((s+2 : ℝ)*(max ‖b‖ ‖bx‖*B)) ∧
      ∀ j t (k : Fin (s+1)), ((U.val j).val.1 t).val k =
        cirVariableGammaMomentTrace hν hr (j : ℝ) heavy a (u j k).val.1 t := by
  let J (j : ℤ) := weightedScalarPriceTimeJet (hw j) (hp j) hT.le s
  let K := max (‖a‖*B) ((s+2 : ℝ)*(max ‖b‖ ‖bx‖*B))
  have hLocal (j : ℤ) : ∃ U : J j, ‖U‖ ≤ K ∧
      ∀ t (k : Fin (s+1)), (U.val.1 t).val k = cirVariableGammaMomentTrace hν hr (j : ℝ) heavy a (u j k).val.1 t := by
    have hl := @exists_cirVariableGammaScalarMomentJet ν rate T hν hr (j : ℝ) heavy (localFinite j)
      hT s a b bx ha hSmooth hMatch (u j) B hB (hNorm j) (hWeak j)
    exact ⟨hl.choose,hl.choose_spec.1,hl.choose_spec.2.1⟩
  let m (j : ℤ) := (hLocal j).choose
  have hn (j : ℤ) : ‖m j‖ ≤ K := (hLocal j).choose_spec.1
  have hValues (j : ℤ) (t : Θ) (i : Fin (s+1)) :
      ((m j).val.1 t).val i = cirVariableGammaMomentTrace hν hr (j : ℝ) heavy a (u j i).val.1 t :=
    (hLocal j).choose_spec.2 t i
  let v₀ (j : ℤ) (t : Θ) : H[j] := (u j 0).val.1 t
  have hK : 0 ≤ K := (norm_nonneg (m 0)).trans (hn 0)
  have hAssembly := exists_cirUniformVariableGammaMomentTraceAssembly hν hr hT.le heavy s
    (fun t => (a t : ℝ → ℝ)) (fun t => Lp.memLp (a t)) v₀
    hPivot m hK hn
    (fun j t => (hValues j t 0).trans (DFunLike.congr_fun
      (cirVariableGammaPivotPairing_apply hν hr (j : ℝ) heavy (a t)) (v₀ j t)))
  let U := hAssembly.choose
  have hU : ∀ j : ℤ, U.val j = m j := hAssembly.choose_spec.2
  refine ⟨U,hAssembly.choose_spec.1,fun j t k => ?_⟩
  exact (congrArg (fun z : J j => (z.val.1 t).val k) (hU j)).trans (hValues j t k)

end DufetelleMath.MathematicalFinance
