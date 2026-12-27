/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightCenteredPricePathInverse
import DufetelleMath.MathematicalFinance.CIRUniformPhysicalClassInverse

/-! Center-independent inverse estimate for the actual centered light CIR block. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2350000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCenteredPricePathUniformGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCenteredPricePathUniformGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "C" => cirHardyMultiplierBudget ν rate false
local notation "P" => cirLightPriceCoefficientPath hν hr j
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "Jc" => cirCenteredGraphMass hν hr j false

/-- The actual centered block on a light price path admits a bounded
inverse, with the same bound on all initial durations and price centers
where the input envelope is common. -/
theorem cirCenteredPricePathInverse_uniform_bound (hT : 0 ≤ T) (hT₀ : T ≤ T₀)
    (a D c L q : C(Θ,B₀)) {κ β M K : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hM : 0 ≤ M) (hK : ‖cirSelectedHorizontalFluxCoefficientMap hν hr j false true‖ ≤ K)
    (hb : ∀ t, ‖(P a t,P D t,P c t)‖ ≤ M) (hL : ∀ t, ‖P L t‖ ≤ M)
    (hq : ∀ t, ‖P q t‖ ≤ M)
    (hG : ∀ t (u : V), cirClosedEnergyMarginal hν hr j false u = 0 →
      κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j false (P a t) (P D t) (P c t) (P L t) 0 (P q t) u u+
        β*‖S u‖^2) :
    let lift := cirLightBochnerPriceCoefficient hν hr j hT
    let A := zeroTraceEvolutionOfClass Jc
      (cirCenteredTranslatedBochnerForm hν hr ξ j false (lift a) (lift D) (lift c) (lift L) 0 (lift q) 0)
    let D₀ := K*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M
    let K₀ := max (Real.exp ((2*β)*T₀)/κ) (1+D₀*Real.exp ((2*β)*T₀)/κ)
    A.IsInvertible ∧ ∀ u, ‖u‖ ≤ K₀*‖A u‖ := by
  intro lift A D₀ K₀
  let σ : C(Θ,B) := 0
  let op (s : W) := zeroTraceEvolutionOfClass Jc
    (cirCenteredTranslatedBochnerForm hν hr ξ j false (lift a) (lift D) (lift c) (lift L) s (lift q) 0)
  have hs (t : Θ) : σ t = 0 := rfl
  have hσ : ∀ t, ‖σ t‖ ≤ M := fun t => (norm_eq_zero.mpr (hs t)).trans_le hM
  have hGσ (t) (u : V) (hu : cirClosedEnergyMarginal hν hr j false u = 0) :
      κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j false (P a t) (P D t) (P c t) (P L t) (σ t) (P q t) u u+
        β*‖S u‖^2 := by rw [hs]; exact hG t u hu
  have hB : (op (boundedBochnerTimePath hT σ)).IsInvertible ∧
      ∀ u, ‖u‖ ≤ K₀*‖op (boundedBochnerTimePath hT σ) u‖ := by
    exact cirCenteredPhysicalClassInverse_uniform_bound hν hr ξ j false hT hT₀ (P a) (P D) (P c)
      (P L) σ (P q) hκ hβ hM hK hb hL hσ hq hGσ
  have h0 : boundedBochnerTimePath hT σ = 0 := by
    apply Lp.ext
    filter_upwards [boundedBochnerTimePath_ae hT σ,Lp.coeFn_zero B ⊤ τ] with t ht ht'
    exact ht.trans ((hs _).trans ht'.symm)
  change (op 0).IsInvertible ∧ ∀ u, ‖u‖ ≤ K₀*‖op 0 u‖
  exact Eq.mp (congrArg (fun s : W => (op s).IsInvertible ∧ ∀ u, ‖u‖ ≤ K₀*‖op s u‖) h0) hB

end DufetelleMath.MathematicalFinance
