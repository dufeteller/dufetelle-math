/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingGammaFibre
import DufetelleMath.MathematicalFinance.CIRConstantStateGraph

/-! Square integrability of the conjugated reference and its energy jet. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
open scoped Topology
variable {ν rate a : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "η" => (gammaMeasure ν rate).withDensity
  (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "ν₀" => zero_lt_one.trans hν
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "H" => (Lp E 2 μe : Type)
local notation "Φ" => (fun b y : ℝ => Real.exp (b*y/2))

include hν hr in
theorem memLp_cirMovingReference_pow (ha : a < rate) (n : ℕ) :
    MemLp (fun z => Φ a z.2 * z.2^n) 2 μe := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let _ : IsFiniteMeasure w := cirPriceBandMeasure_finite j
  let _ : IsFiniteMeasure η := cirFactorEnergyMeasure_finite hν hr heavy
  let σ (y : ℝ) := if heavy then 1+y else 1
  have hc : Continuous σ := by cases heavy <;> simp [σ] <;> fun_prop
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  have hi : Integrable (fun y => (Φ a y * y^n)^2) η := by
    rw [integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hi := integrable_gammaMeasure_expTilt_pow ν₀ hr ha (n*2)
    have he : Integrable (fun y => σ y*(Real.exp (a*y)*y^(n*2))) γ := by
      cases heavy
      · simpa only [σ,Bool.false_eq_true,↓reduceIte,one_mul] using hi
      · refine (hi.add (integrable_gammaMeasure_expTilt_pow ν₀ hr ha (n*2+1))).congr ?_
        exact ae_of_all _ fun y => by simp only [σ,↓reduceIte,Pi.add_apply,pow_succ]; ring
    refine he.congr ?_
    filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
    have hs : 0 ≤ σ y := by cases heavy <;> simp [σ]; positivity
    rw [ENNReal.toReal_ofReal hs,smul_eq_mul,mul_pow,←pow_mul,← Real.exp_nat_mul,
      show (↑(2:ℕ):ℝ)*(a*y/2) = a*y by push_cast; ring]
  exact hi.comp_snd (μ := w)

include hν hr in
theorem memLp_cirMovingReference (ha : a ≤ rate/4) :
    MemLp (fun z => Φ a z.2) 2 μe := by
  simpa only [pow_zero,mul_one] using
    memLp_cirMovingReference_pow hν hr j heavy (lt_of_le_of_lt ha (by linarith)) 0

include hν hr in
theorem memLp_cirMovingReference_root (ha : a ≤ rate/4) :
    MemLp (fun z => Φ a z.2 * Real.sqrt z.2) 2 μe := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let _ : IsFiniteMeasure w := cirPriceBandMeasure_finite j
  let _ : IsFiniteMeasure η := cirFactorEnergyMeasure_finite hν hr heavy
  have hf : MemLp (fun y => Φ a y * Real.sqrt y) 2 η :=
    (Lp.memLp _).ae_eq (cirMovingRootFibre_ae hν hr heavy ha)
  exact (memLp_two_iff_integrable_sq (by fun_prop)).mpr (hf.integrable_sq.comp_snd (μ := w))

noncomputable def cirFactorPair (f g : ℝ → ℝ) (z : ℝ × ℝ) : E :=
  WithLp.toLp 2 ![f z.2,0,g z.2]

noncomputable def cirReferenceTiltJet (a : ℝ) : ℝ × ℝ → E :=
  cirFactorPair (Φ a) (fun y => (a/2 * Φ a y) * Real.sqrt y)

include hν hr in
theorem memLp_cirReferenceTiltJet (ha : a ≤ rate/4) :
    MemLp (cirReferenceTiltJet a) 2 μe := by
  apply MemLp.of_eval_piLp
  intro i
  fin_cases i
  · exact memLp_cirMovingReference hν hr j heavy ha
  · exact MemLp.zero
  · have h : MemLp (fun z => a/2 * Φ a z.2 * Real.sqrt z.2) 2 μe := by
      simp only [mul_assoc]
      exact (memLp_cirMovingReference_root hν hr j heavy ha).const_mul _
    exact h

end DufetelleMath.MathematicalFinance
