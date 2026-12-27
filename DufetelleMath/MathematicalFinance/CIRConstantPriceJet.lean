/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Square-integrable jets of price profiles constant in the CIR factor. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- A price profile and its horizontal derivative lift to a physical jet
with vanishing factor derivative. -/
noncomputable def cirConstantPriceJet (ν rate : ℝ) (l lx : ℝ → ℝ) (z : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![l z.1, Real.sqrt (rate*z.2/ν)*lx z.1, 0]

/-- The original gamma factor and its heavy reweighting both have finite mass. -/
theorem cirFactorEnergyMeasure_finite {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (heavy : Bool) :
    IsFiniteMeasure ((gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))) := by
  let γ := gammaMeasure ν rate
  let τ := γ.withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  let m (y : ℝ) := Real.sqrt (rate*y/ν)
  have : NullSingletonClass γ := by unfold γ gammaMeasure; infer_instance
  have hγ : ∀ᵐ y ∂γ, 0 < y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate, γ.ae_ne (0 : ℝ)] with y hy hz
    exact lt_of_le_of_ne hy hz.symm
  have hτ : ∀ᵐ y ∂τ, 0 < y := (withDensity_absolutelyContinuous γ _).ae_le hγ
  have hs : MemLp m 2 τ := (cirRankOneFactorProfiles_memLp hν hr heavy).1
  have hi : MemLp (fun y => (m y)⁻¹) 2 τ := (cirRankOneFactorProfiles_memLp hν hr heavy).2
  have hI : Integrable (fun _ : ℝ => (1 : ℝ)) τ := by
    apply (hs.integrable_mul hi).congr
    filter_upwards [hτ] with y hy
    change m y*(m y)⁻¹ = 1
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (div_pos (mul_pos hr hy) (by linarith))).ne'
  exact (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).1 hI

/-- A weighted square-integrable price profile and price derivative lift
to square-integrable stationary jets at both factor weights. -/
theorem memLp_cirConstantPriceJet {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) {l lx : ℝ → ℝ}
    (hl : MemLp l 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)))
    (hx : MemLp lx 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j))) :
    MemLp (cirConstantPriceJet ν rate l lx) 2 (cirEnergyMeasure ν rate j heavy) := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let τ := (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  let m (y : ℝ) := Real.sqrt (rate*y/ν)
  have : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  have : IsFiniteMeasure τ := cirFactorEnergyMeasure_finite hν hr heavy
  have hm : MemLp m 2 τ := (cirRankOneFactorProfiles_memLp hν hr heavy).1
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 τ := memLp_const 1
  have e (f : ℝ → ℝ) (hf : MemLp f 2 w) (g : ℝ → ℝ) (hg : MemLp g 2 τ) :
      MemLp (fun z : ℝ × ℝ => f z.1*g z.2) 2 (w.prod τ) := by
    let P := productL2TensorRight w hg (hf.toLp f)
    have hP := productL2TensorRight_ae w hg (hf.toLp f)
    refine (Lp.memLp P).ae_eq (hP.trans ?_)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := w) (ν := τ)).ae_eq_comp hf.coeFn_toLp]
      with z hz
    exact congrArg (fun t => t*g z.2) hz
  change MemLp (cirConstantPriceJet ν rate l lx) 2 (w.prod τ)
  apply MemLp.of_eval_piLp
  intro i
  fin_cases i
  · change MemLp (fun z : ℝ × ℝ => l z.1) 2 (w.prod τ)
    simpa only [mul_one] using e l hl _ h1
  · change MemLp (fun z : ℝ × ℝ => m z.2*lx z.1) 2 (w.prod τ)
    simpa only [mul_comm] using e lx hx m hm
  · change MemLp (fun _ : ℝ × ℝ => (0 : ℝ)) 2 (w.prod τ)
    exact MemLp.zero

end DufetelleMath.MathematicalFinance
