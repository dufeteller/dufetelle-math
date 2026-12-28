/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimePivotMarginal

/-! A probability measure at every date of a centered CIR pivot trace. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTimePivotProbabilityGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTimePivotProbabilityGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "γ" => gammaMeasure ν rate
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "W" => (Lp ℝ 2 w : Type)
local notation "M" => cirEnergyPivotMarginal hν hr j heavy

/-- A centered perturbation of relative density one preserves the
prescribed price marginal and unit mass when the total pivot is nonnegative. -/
theorem exists_cirEnergyPivotCentered_probability (f : H) (hcenter : M f = 0)
    (hpos : ∀ᵐ z ∂μe, 0 ≤ 1+f z) (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ : Q ≪ w) :
    ∃ r : ℝ × ℝ → ℝ, Measurable r ∧ r =ᵐ[μe] f ∧
      let ρ := (Q.prod γ).withDensity (fun z => ENNReal.ofReal (1+r z))
      ρ.map Prod.fst = Q ∧ IsProbabilityMeasure ρ := by
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let r := (Lp.aestronglyMeasurable f).mk f
  have hm : Measurable r := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf : f =ᵐ[μe] r := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hμ : (w).prod γ ≤ μe := cirLightMeasure_le hν hr j heavy
  have hAC : (w).prod γ ≪ μe := Measure.absolutelyContinuous_of_le hμ
  have hp : ∀ᵐ z ∂Q.prod γ, 0 ≤ 1+r z := by
    refine ((hQ.prod (Measure.AbsolutelyContinuous.rfl : γ ≪ γ)).trans hAC).ae_le ?_
    filter_upwards [hpos,hf] with z hz hrepr
    exact hrepr ▸ hz
  have hi : Integrable (fun z => r z ^ 2) ((w).prod γ) :=
    ((Lp.memLp f).ae_eq hf).integrable_sq.mono_measure hμ
  have hI : ∀ᵐ x ∂w, Integrable (fun y => r (x,y)) γ := by
    filter_upwards [hi.prod_right_ae] with x hx
    have hMeas : Measurable (fun y => r (x,y)) := hm.comp measurable_prodMk_left
    exact ((memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr hx).integrable (by norm_num)
  have hMean := cirEnergyPivotMarginal_ae hν hr j heavy f
  rw [hcenter] at hMean
  have hC : ∀ᵐ x ∂w, (∫ y, r (x,y) ∂γ) = 0 := by
    filter_upwards [hMean,Lp.coeFn_zero ℝ 2 w,Measure.ae_ae_of_ae_prod (hAC.ae_eq hf)] with x he hz hxy
    exact (integral_congr_ae hxy).symm.trans (he.symm.trans hz)
  exact ⟨r,hm,hf.symm,
    cirCenteredRelativeDensity_priceMarginal (lt_trans zero_lt_one hν) hr Q r hm hp (hQ.ae_le (hI.and hC))⟩

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)

/-- Positivity of the total continuous pivot and almost-everywhere
centering of its energy correction determine a probability measure
at every time, including the initial time. -/
theorem exists_cirCenteredTimePivot_probability (hT : 0 ≤ T) (g : G)
    (hcenter : ∀ᵐ t ∂τ, cirClosedEnergyMarginal hν hr j heavy (g.val.1 t) = 0)
    (hpos : ∀ t : Icc (0 : ℝ) T, ∀ᵐ z ∂μe, 0 ≤ 1+zeroTracePivotTrace hT S g t z)
    (Q : Icc (0 : ℝ) T → Measure ℝ) [∀ t, IsProbabilityMeasure (Q t)] (hQ : ∀ t, Q t ≪ w) :
    ∀ t : Icc (0 : ℝ) T, ∃ r : ℝ × ℝ → ℝ, Measurable r ∧ r =ᵐ[μe] zeroTracePivotTrace hT S g t ∧
      let ρ := ((Q t).prod γ).withDensity (fun z => ENNReal.ofReal (1+r z))
      ρ.map Prod.fst = Q t ∧ IsProbabilityMeasure ρ := by
  intro t
  have ht := cirEnergyPivotMarginal_zeroTrace_of_ae hν hr j heavy hT g hcenter t
  exact exists_cirEnergyPivotCentered_probability hν hr j heavy (zeroTracePivotTrace hT S g t) ht (hpos t) (Q t) (hQ t)

end DufetelleMath.MathematicalFinance
