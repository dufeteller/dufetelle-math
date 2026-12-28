/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedFactorLocalJet
import DufetelleMath.MathematicalFinance.CIRMarkedFactorAssembly

/-! Uniform price jets for a marked gamma moment of an energy state. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformEnergyMapGraphGroup cirUniformEnergyMapGraphSpace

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

local notation "State" => (ℝ × ℝ)
local notation "Pos" => {z : State | 0 < z.2}
local notation "M[" j "]" =>
  cirPivotFactorPairing hν hr (j : ℝ) heavy (cirGammaFactorMoment_memLp hν hr).1

/-- Operator bound for a marked moment of an energy jet. The same constant
works at both weights and does not depend on the center or time horizon. -/
noncomputable def cirMarkedFactorJetBound (ν : ℝ) (s : ℕ) (C B : ℝ) : ℝ :=
  let A := Real.sqrt (1+1/ν)*C*B
  max (2^s*A) ((s+2 : ℝ)*(2^(s+1)*A))

/-- The order zero value of the global jet is the marked pivot moment on
every band, at every date. -/
theorem exists_cirUniformMarkedFactorJet (s : ℕ) (b : ℕ → Θ → State → ℝ)
    (hm : ∀ k t, Measurable (b k t)) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k t z, ‖b k t z‖ ≤ C)
    (hc : ∀ k z, Continuous (fun t => b k t z))
    (hs : ∀ k ≤ s, ∀ t, ContDiffOn ℝ ∞ (b k t) Pos)
    (hd : ∀ k ≤ s, ∀ t x y, 0 < y → HasDerivAt (fun r => b k t (r,y)) (b (k+1) t (x,y)) x)
    (u : ∀ j : ℤ, Fin (s+1) → G[j]) {B : ℝ} (hB : 0 ≤ B)
    (hNorm : ∀ j k, ‖u j k‖ ≤ B)
    (hWeak : ∀ (j : ℤ) (i : Fin s) (test : cirInteriorTests),
      (cirPriceValueTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.succ).val.2 =
        (cirPriceWeakDerivativeTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.castSucc).val.2)
    (hPivot : ∀ (j k : ℤ) (t : Θ),
      cirEnergyPivot_changeCenter ν₀ hr heavy j k ((u j 0).val.1 t) = (u k 0).val.1 t) :
    ∃ U : cirUniformScalarPriceTimeSpace hT.le s, ‖U‖ ≤ cirMarkedFactorJetBound ν s C B ∧
      ∀ j t, ((U.val j).val.1 t).val 0 = M[j] (boundedRealLpMultiplier
        (hm 0 t).aestronglyMeasurable (ae_of_all _ (hb 0 t)) ((u j 0).val.1 t)) := by
  let J (j : ℤ) := weightedScalarPriceTimeJet (hw j) (hp j) hT.le s
  have he (j : ℤ) := @exists_cirMarkedFactorLocalJet ν rate T hν hr hT j heavy (localFinite j)
    s b hm C hC hb hc hs hd (u j) B hB (hNorm j) (hWeak j)
  let m (j : ℤ) : J j := (he j).choose
  have hn (j : ℤ) : ‖m j‖ ≤ cirMarkedFactorJetBound ν s C B := (he j).choose_spec.1
  have hK : 0 ≤ cirMarkedFactorJetBound ν s C B := by
    refine le_max_of_le_left ?_
    exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) hB)
  have hv := exists_cirUniformMarkedFactorMomentTraceAssembly hν hr hT.le heavy s (b 0)
    (hm 0) (hb 0) (fun j t => (u j 0).val.1 t) hPivot m hK hn
    (fun j => (he j).choose_spec.2)
  refine hv.elim fun U hU => ⟨U,hU.1,fun j t => ?_⟩
  exact (congrArg (fun z : J j => (z.val.1 t).val 0) (hU.2 j)).trans ((he j).choose_spec.2 t)

end DufetelleMath.MathematicalFinance
