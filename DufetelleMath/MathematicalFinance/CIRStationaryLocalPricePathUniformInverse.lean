/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyPricePathCoefficientBudget
import DufetelleMath.MathematicalFinance.CIRStationaryVerticalScoreClass
import DufetelleMath.MathematicalFinance.CIRUniformPhysicalClassInverse

/-! Stationary local inverse at both weights from one bounded price envelope. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirStationaryLocalPathGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirStationaryLocalPathGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "P" => cirPriceCoefficientLiftWeight hν hr j heavy
local notation "vscore" => cirStationaryVerticalTestScoreClass (rate := rate) hν j heavy
local notation "H" => cirHardyMultiplierBudget ν rate false

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] in
/-- The factor logarithmic test correction has magnitude at most one,
independently of the weight or price center. -/
theorem norm_cirStationaryVerticalTestScoreClass_le : ‖vscore‖ ≤ 1 := by
  apply cirCoefficient_norm_le_of_ae j heavy zero_le_one
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy,
    cirStationaryVerticalTestScoreClass_ae (rate := rate) hν j heavy] with z hz hs
  rw [hs]
  cases heavy
  · simp
  · simp only [ite_true, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ 1+z.2))]
    exact inv_le_one_of_one_le₀ (by linarith)

/-- A common physical price envelope and local Gårding estimate bound
the inverse at either stationary weight, including the actual vertical score. -/
theorem cirStationaryLocalPricePathInverse_uniform_bound (hT : 0 ≤ T) (hT₀ : T ≤ T₀)
    (a D c L q : C(Θ,B₀)) {κ β M : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β) (hM : 1 ≤ M)
    (hb : ∀ t, ‖(a t,D t,c t)‖ ≤ M) (hL : ∀ t, ‖L t‖ ≤ M) (hq : ∀ t, ‖q t‖ ≤ M)
    (hG : ∀ t (u : V), κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy
      (P (a t)) (P (D t)) (P (c t)) (P (L t)) vscore (P (q t)) u u+β*‖S u‖^2) :
    let lift := cirBochnerPriceCoefficientWeight hν hr j heavy hT
    let σ := cirStationaryVerticalBochnerTestScore hν (rate := rate) j heavy hT
    let A := zeroTraceEvolutionOfClass J (cirBochnerTranslatedSpatialForm hν hr ξ j heavy false
      (lift a) (lift D) (lift c) (lift L) σ (lift q) 0)
    let D₀ := cirLocalFluxCoefficientBudget ν rate*M*(1+Real.sqrt (rate/ν)*H*M)+(ξ^2/2)*(1+H*M)+M
    let K₀ := max (Real.exp ((2*β)*T₀)/κ) (1+D₀*Real.exp ((2*β)*T₀)/κ)
    A.IsInvertible ∧ ∀ u, ‖u‖ ≤ K₀*‖A u‖ := by
  intro lift σ A D₀ K₀
  let p (f : C(Θ,B₀)) : C(Θ,B) := ⟨fun t => P (f t),(P).continuous.comp f.continuous⟩
  let σ₀ : C(Θ,B) := ContinuousMap.const _ vscore
  have hP (f : B₀) : ‖P f‖ ≤ ‖f‖ :=
    ((P).le_of_opNorm_le (norm_cirPriceCoefficientLiftWeight_le hν hr j heavy) f).trans_eq (one_mul _)
  have hb' (t : Θ) : ‖(p a t,p D t,p c t)‖ ≤ M := by
    change max ‖P (a t)‖ (max ‖P (D t)‖ ‖P (c t)‖) ≤ M
    exact (max_le_max (hP _) (max_le_max (hP _) (hP _))).trans (hb t)
  have hL' (t : Θ) : ‖p L t‖ ≤ M := (hP _).trans (hL t)
  have hq' (t : Θ) : ‖p q t‖ ≤ M := (hP _).trans (hq t)
  have hσ' (t : Θ) : ‖σ₀ t‖ ≤ M := (norm_cirStationaryVerticalTestScoreClass_le (rate := rate) hν j heavy).trans hM
  have hK : ‖cirSelectedHorizontalFluxCoefficientMap hν hr j heavy false‖ ≤ cirLocalFluxCoefficientBudget ν rate :=
    norm_cirLocalHorizontalFluxCoefficientMap_uniform_le hν hr j heavy
  exact cirLocalPhysicalClassInverse_uniform_bound hν hr ξ j heavy hT hT₀ (p a) (p D) (p c) (p L) σ₀ (p q)
    hκ hβ (zero_le_one.trans hM) hK hb' hL' hσ' hq' hG

end DufetelleMath.MathematicalFinance
