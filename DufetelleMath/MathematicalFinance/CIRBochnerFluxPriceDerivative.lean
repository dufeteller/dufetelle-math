/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeakFluxPriceDerivative
import Foundations.Analysis.BochnerTranslationDerivative
import Foundations.Analysis.BochnerStrongOperatorLimit
import Foundations.Analysis.HigherTranslationDerivatives

/-! Bochner price derivatives of weakly differentiable normalized flux data. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "W" => (Lp (H × H) 2 τ : Type)

omit [IsLocallyFiniteMeasure μe] in
/-- The two normalized flux coordinates have the stated weak price
derivatives for almost every time. -/
def cirBochnerFluxHasWeakPriceDerivative (f fₓ : W) : Prop :=
  ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative j heavy (f t).1 (fₓ t).1 ∧
    cirFluxHasWeakPriceDerivative j heavy (f t).2 (fₓ t).2

/-- A square-integrable weak price derivative of the normalized flux pair
is the strong derivative of its Bochner price translation. -/
theorem hasDerivAt_cirBochnerFluxPriceOrbit_of_weakDerivative (f fₓ : W)
    (h : cirBochnerFluxHasWeakPriceDerivative j heavy f fₓ) :
    HasDerivAt (fun d : ℝ => cirBochnerPriceShiftFluxPair hν hr j heavy d f) fₓ 0 := by
  let P (d : ℝ) := cirPriceShiftFluxPair hν hr j d heavy
  refine hasDerivAt_bochnerTranslation_of_ae P (cirPriceShiftFluxPair_zero hν hr j heavy)
    (cirPriceShiftFluxPair_add hν hr j heavy) (show 0 ≤ (1/2 : ℝ) by norm_num) ?_ f fₓ ?_
  · intro d
    rw [show (1/2 : ℝ)*|d| = |d|/2 by ring]
    exact norm_cirPriceShiftFluxPair_le hν hr j heavy d
  · filter_upwards [h] with t ht
    have h₁ := hasDerivAt_cirFluxPriceOrbit_of_weakDerivative hν hr j heavy (f t).1 (fₓ t).1 ht.1
    have h₂ := hasDerivAt_cirFluxPriceOrbit_of_weakDerivative hν hr j heavy (f t).2 (fₓ t).2 ht.2
    exact h₁.prodMk h₂

/-- The normalized flux-pair increment is bounded by the Bochner norm of
its weak price derivative, uniformly over all price centers. -/
theorem norm_cirBochnerPriceShiftFluxPair_sub_le_of_weakDerivative (f fₓ : W)
    (h : cirBochnerFluxHasWeakPriceDerivative j heavy f fₓ) (d : ℝ) :
    ‖(cirPriceShiftFluxPair hν hr j d heavy).compLpL 2 τ f-f‖ ≤
      (Real.exp (|d|/2) * |d|)*‖fₓ‖ := by
  simpa only [cirBochnerPriceShiftFluxPair,mul_right_comm] using
    norm_cirBochnerPriceShiftFluxPair_sub_le_of_deriv hν hr j heavy f fₓ
      (hasDerivAt_cirBochnerFluxPriceOrbit_of_weakDerivative hν hr j heavy f fₓ h) d

/-- Weak derivatives of the normalized data give the local positive-shift
estimate used by the centered and local evolution bounds. -/
theorem eventually_norm_cirBochnerPriceShiftFluxPair_sub_le_of_weakDerivative (f fₓ : W)
    (h : cirBochnerFluxHasWeakPriceDerivative j heavy f fₓ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      ‖(cirPriceShiftFluxPair hν hr j d heavy).compLpL 2 τ f-f‖ ≤
        (Real.exp (1/2)*‖fₓ‖)*d := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono inf_le_left] with d hpos hsmall
  have hd : 0 < d := hpos
  have hB := norm_cirBochnerPriceShiftFluxPair_sub_le_of_weakDerivative hν hr j heavy f fₓ h d
  rw [abs_of_pos hd,mul_right_comm] at hB
  exact hB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith : d/2 ≤ 1/2)) (norm_nonneg _)) hd.le)

omit [IsLocallyFiniteMeasure μe] in
/-- The price orbit of an arbitrary square-integrable normalized flux pair
is continuous in the Bochner norm. -/
theorem continuous_cirBochnerFluxPriceOrbit (f : W) :
    Continuous (fun d : ℝ => cirBochnerPriceShiftFluxPair hν hr j heavy d f) := by
  rw [continuous_iff_continuousAt]
  intro x
  let A (d : ℝ) := cirPriceShiftFluxPair hν hr j d heavy
  let C := Real.exp (|x|/2)+1
  have he : ∀ᶠ d : ℝ in 𝓝 x, Real.exp (|d|/2) ≤ C := by
    have hc : Continuous (fun d : ℝ => Real.exp (|d|/2)) := by fun_prop
    exact (hc.continuousAt.tendsto.eventually
      (gt_mem_nhds (show Real.exp (|x|/2) < C by dsimp only [C]; linarith))).mono fun _ hd => hd.le
  have hB : ∀ᶠ d in 𝓝 x, ‖A d‖ ≤ C := he.mono fun d hd =>
    (norm_cirPriceShiftFluxPair_le hν hr j heavy d).trans hd
  apply tendsto_compLpL_of_pointwise A (A x) f hB
  intro v
  have h₁ := continuous_cirFluxPriceOrbit hν hr j heavy v.1
  have h₂ := continuous_cirFluxPriceOrbit hν hr j heavy v.2
  exact (h₁.prodMk h₂).continuousAt.tendsto

/-- Any finite chain of Bochner weak price derivatives gives the corresponding
smooth translated flux-pair family, with its iterated derivatives identified. -/
theorem contDiff_cirBochnerFluxPriceOrbit_of_weakDerivativeChain (f : ℕ → W) (n : ℕ)
    (h : ∀ k < n, cirBochnerFluxHasWeakPriceDerivative j heavy (f k) (f (k+1))) :
    ContDiff ℝ n (fun d : ℝ => cirBochnerPriceShiftFluxPair hν hr j heavy d (f 0)) ∧
      ∀ k ≤ n, iteratedDeriv k (fun d : ℝ => cirBochnerPriceShiftFluxPair hν hr j heavy d (f 0)) =
        fun d : ℝ => cirBochnerPriceShiftFluxPair hν hr j heavy d (f k) :=
  contDiff_translationOrbit_of_derivativeChain (cirBochnerPriceShiftFluxPair hν hr j heavy)
    (cirBochnerPriceShiftFluxPair_add hν hr j heavy) f n
    (fun k _ => continuous_cirBochnerFluxPriceOrbit hν hr j heavy (f k)) fun k hk =>
      hasDerivAt_cirBochnerFluxPriceOrbit_of_weakDerivative hν hr j heavy (f k) (f (k+1)) (h k hk)

end

end DufetelleMath.MathematicalFinance
