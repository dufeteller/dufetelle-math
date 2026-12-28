/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryCenterFluxBudget
import DufetelleMath.MathematicalFinance.CIRHeavyRankFluxOrbit
import DufetelleMath.MathematicalFinance.CIRConstantPriceJet
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The short-time center-defect estimate holds at every prescribed price order. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "H₀" => (Lp ℝ 2 w : Type)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "F" => (Lp (H × H) 2 τ : Type)

/-- A common physical translation of the reference scalar price paths
lifts to the same translation of the normalized Bochner center flux. -/
theorem cirStationaryCenterFluxPair_time_priceShift (hT : 0 ≤ T) (f g : C(Θ,H₀ × H₀)) (d : ℝ)
    (hfg : ∀ t, ∀ᵐ x ∂w, (g t).1 x = (f t).1 (x+d) ∧ (g t).2 x = (f t).2 (x+d)) :
    let L := (cirStationaryCenterFluxPairMap hν hr j heavy).compLpL 2 τ
    cirBochnerPriceShiftFluxPair hν hr j heavy d (L (clampedContinuousTimeToLp hT f)) =
      L (clampedContinuousTimeToLp hT g) := by
  intro L
  let Q := cirPriceShiftFluxPair hν hr j d heavy
  let A (z : ℝ × ℝ) := (z.1+d,z.2)
  let q := quasiMeasurePreserving_cirPriceShift ν₀ hr j d heavy
  let η := (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  let _ : IsFiniteMeasure η := cirFactorEnergyMeasure_finite hν hr heavy
  have p : Measure.QuasiMeasurePreserving Prod.fst μe w := Measure.quasiMeasurePreserving_fst (ν := η)
  let F₀ := L (clampedContinuousTimeToLp hT f)
  let F₁ := L (clampedContinuousTimeToLp hT g)
  apply Lp.ext
  filter_upwards [Q.coeFn_compLpL F₀,cirStationaryCenterFluxPair_time_ae hν hr j heavy hT f,
    cirStationaryCenterFluxPair_time_ae hν hr j heavy hT g] with t hQ h₀ h₁
  have hQ' : (Q.compLpL 2 τ F₀) t = Q (F₀ t) := hQ
  change (Q.compLpL 2 τ F₀) t = F₁ t
  rw [hQ']
  apply Prod.ext
  · apply Lp.ext
    have hS := cirPriceShiftLp_ae ν₀ hr j d heavy (F₀ t).1
    filter_upwards [hS,q.ae h₀,h₁,p.ae (hfg (clampTimeInterval hT t))] with z hS h₀ h₁ hp
    change ((Q (F₀ t)).1 : H) z = (F₁ t).1 z
    change ((Q (F₀ t)).1 : H) z = (F₀ t).1 (A z) at hS
    exact hS.trans (h₀.1.trans ((congrArg (·*Real.sqrt (rate*z.2/ν)) hp.1.symm).trans h₁.1.symm))
  · apply Lp.ext
    have hS := cirPriceShiftLp_ae ν₀ hr j d heavy (F₀ t).2
    filter_upwards [hS,q.ae h₀,h₁,p.ae (hfg (clampTimeInterval hT t))] with z hS h₀ h₁ hp
    change ((Q (F₀ t)).2 : H) z = (F₁ t).2 z
    change ((Q (F₀ t)).2 : H) z = (F₀ t).2 (A z) at hS
    exact hS.trans (h₀.2.trans ((congrArg (·*Real.sqrt z.2) hp.2.symm).trans h₁.2.symm))

/-- Every price jet of the stationary defect has the same square-root duration
factor as the defect itself, at both factor weights. -/
theorem norm_iteratedDeriv_cirStationaryCenterFluxPair_time_le (hT : 0 ≤ T)
    (f : C(Θ,H₀ × H₀)) (g : ℝ → C(Θ,H₀ × H₀)) {n : ℕ} (hg : ContDiff ℝ n g)
    (hfg : ∀ d t, ∀ᵐ x ∂w, (g d t).1 x = (f t).1 (x+d) ∧ (g d t).2 x = (f t).2 (x+d)) :
    let L := (cirStationaryCenterFluxPairMap hν hr j heavy).compLpL 2 τ
    ‖iteratedDeriv n (fun d => cirBochnerPriceShiftFluxPair hν hr j heavy d (L (clampedContinuousTimeToLp hT f))) 0‖ ≤
      (cirRankOneLiftBudget ν rate false*max 1 (Real.sqrt (ν/rate)))*Real.sqrt T*‖iteratedDeriv n g 0‖ := by
  intro L
  let M : C(Θ,H₀ × H₀) →L[ℝ] F := L.comp (clampedContinuousTimeToLp hT)
  have he (d : ℝ) : cirBochnerPriceShiftFluxPair hν hr j heavy d (L (clampedContinuousTimeToLp hT f)) =
      (M ∘ g) d := cirStationaryCenterFluxPair_time_priceShift hν hr j heavy hT f (g d) d (hfg d)
  rw [funext he]
  have hD : iteratedDeriv n (M ∘ g) 0 = M (iteratedDeriv n g 0) := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [M.iteratedFDeriv_comp_left hg.contDiffAt (show (n : ℕ∞ω) ≤ n from le_rfl)]
    rfl
  rw [hD]
  exact norm_cirStationaryCenterFluxPair_time_le hν hr j heavy hT _

end DufetelleMath.MathematicalFinance
