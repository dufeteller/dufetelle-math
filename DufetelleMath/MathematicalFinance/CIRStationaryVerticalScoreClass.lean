/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerCoefficientDerivative
import Foundations.Analysis.BoundedBochnerTimePath

/-! Concrete bounded stationary vertical test scores and their constant price orbits. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "S" => fun z : ℝ × ℝ => if heavy then (1+z.2)⁻¹ else 0

include hν in
private theorem memLp_cirStationaryVerticalTestScore : MemLp S ⊤ μe := by
  have hm : Measurable S := by cases heavy <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  refine memLp_top_of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy] with z hz
  cases heavy
  · simp
  · have h₀ : 0 ≤ (1+z.2)⁻¹ := inv_nonneg.mpr (by linarith)
    change ‖(1+z.2)⁻¹‖ ≤ 1
    rw [Real.norm_of_nonneg h₀]
    exact inv_le_one_of_one_le₀ (by linarith)

/-- The factor logarithmic test correction is zero at the light weight
and `(1+y)⁻¹` at the heavy weight. -/
noncomputable def cirStationaryVerticalTestScoreClass : B :=
  (memLp_cirStationaryVerticalTestScore (rate := rate) hν j heavy).toLp S

/-- The bounded class has the physical logarithmic-score representative. -/
theorem cirStationaryVerticalTestScoreClass_ae :
    cirStationaryVerticalTestScoreClass (rate := rate) hν j heavy =ᵐ[μe] S :=
  (memLp_cirStationaryVerticalTestScore (rate := rate) hν j heavy).coeFn_toLp

/-- The stationary vertical correction is invariant under translation in price. -/
theorem cirStationaryVerticalTestScoreClass_priceShift (d : ℝ) :
    cirPriceShiftCoefficient ν₀ hr j d heavy (cirStationaryVerticalTestScoreClass hν j heavy) =
      cirStationaryVerticalTestScoreClass hν j heavy := by
  let σ : B := cirStationaryVerticalTestScoreClass hν j heavy
  let Q := quasiMeasurePreserving_cirPriceShift ν₀ hr j d heavy
  apply Lp.ext
  have hσ := cirStationaryVerticalTestScoreClass_ae (rate := rate) hν j heavy
  filter_upwards [cirPriceShiftCoefficient_ae ν₀ hr j d heavy σ,Q.ae_eq_comp hσ,hσ] with z h₀ h₁ h₂
  exact h₀.trans (h₁.trans h₂.symm)

/-- The stationary score on the bounded time space is a constant path. -/
noncomputable def cirStationaryVerticalBochnerTestScore (hT : 0 ≤ T) : W :=
  boundedBochnerTimePath hT (ContinuousMap.const _ (cirStationaryVerticalTestScoreClass (rate := rate) hν j heavy))

/-- Its physical representative is valid at almost every date. -/
theorem cirStationaryVerticalBochnerTestScore_ae (hT : 0 ≤ T) :
    ∀ᵐ t ∂τ, cirStationaryVerticalBochnerTestScore hν (rate := rate) j heavy hT t =ᵐ[μe] S := by
  let σ : B := cirStationaryVerticalTestScoreClass hν j heavy
  filter_upwards [boundedBochnerTimePath_ae hT (ContinuousMap.const _ σ)] with t ht
  have ht' : cirStationaryVerticalBochnerTestScore hν (rate := rate) j heavy hT t = σ := ht
  exact (EventuallyEq.of_eq (congrArg (fun x : B => (x : (ℝ × ℝ) → ℝ)) ht')).trans
    (cirStationaryVerticalTestScoreClass_ae hν j heavy)

/-- The time-dependent class has a constant price orbit. -/
theorem cirStationaryVerticalBochnerTestScore_priceShift (hT : 0 ≤ T) (d : ℝ) :
    let σ := cirStationaryVerticalBochnerTestScore hν (rate := rate) j heavy hT
    cirBochnerPriceShiftCoefficient ν₀ hr j heavy τ d σ = σ := by
  intro σ
  let c : B := cirStationaryVerticalTestScoreClass hν j heavy
  let Q := cirPriceShiftCoefficientMap ν₀ hr j d heavy
  have hC : ∀ᵐ t ∂τ, σ t = c := boundedBochnerTimePath_ae hT (ContinuousMap.const _ c)
  apply Lp.ext
  change (Q.compLpL ⊤ τ σ) =ᵐ[τ] σ
  filter_upwards [Q.coeFn_compLpL σ,hC] with t h₀ ht
  exact h₀.trans ((congrArg Q ht).trans ((cirStationaryVerticalTestScoreClass_priceShift hν hr j heavy d).trans ht.symm))

/-- In particular, the stationary vertical correction adds no price derivative. -/
theorem contDiff_cirStationaryVerticalBochnerTestScore_priceOrbit (hT : 0 ≤ T) (n : ℕ) :
    let σ := cirStationaryVerticalBochnerTestScore hν (rate := rate) j heavy hT
    ContDiff ℝ n (fun d => cirBochnerPriceShiftCoefficient ν₀ hr j heavy τ d σ) := by
  intro σ
  have h : (fun d => cirBochnerPriceShiftCoefficient ν₀ hr j heavy τ d σ) = fun _ => σ :=
    funext (cirStationaryVerticalBochnerTestScore_priceShift hν hr j heavy hT)
  rw [h]
  exact contDiff_const

end DufetelleMath.MathematicalFinance
