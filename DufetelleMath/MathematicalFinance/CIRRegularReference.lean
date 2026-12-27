/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProbabilityReference
import DufetelleMath.MathematicalFinance.CIRMassPriceProfiles

/-! Uniform domination and time continuity of the reference density ratios. -/

open MeasureTheory Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate a b : ℝ} (hν : 1 < ν) (hr : 0 < rate) (T : ℝ)

/-- The reference product is normalized, with a bounded continuous
density relative to the central light band, pointwise continuous in time. -/
def IsCIRRegularReference (ν rate T : ℝ) (p : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : Icc (0 : ℝ) T, IsCIRProbabilityReference ν rate (p t.val)) ∧
  (∀ t : Icc (0 : ℝ) T, Continuous (fun x => p t.val x / cirPriceBandWeight 0 x)) ∧
  (∀ x, Continuous (fun t : Icc (0 : ℝ) T => p t.val x / cirPriceBandWeight 0 x)) ∧
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : Icc (0 : ℝ) T) x, ‖p t.val x / cirPriceBandWeight 0 x‖ ≤ B

include hν hr

theorem isCIRRegularReference_stationary (hb : 1 ≤ b) :
    IsCIRRegularReference ν rate T (fun _ => cirStationaryPriceDensity b) := by
  obtain ⟨B,hB,h⟩ := exists_cirStationaryMassPriceProfile_bound hb
  exact ⟨fun _ => isCIRProbabilityReference_stationary hν hr hb,
    fun _ => (contDiff_cirStationaryMassPriceProfile b).continuous,
    fun _ => continuous_const,B,hB,fun _ x => (h x).1⟩

theorem isCIRRegularReference_gaussian (ha : 0 < a) (hb : 1 ≤ b) :
    IsCIRRegularReference ν rate T (cirGaussianCompensatedPriceDensityAt a b) := by
  obtain ⟨B,hB,h⟩ := exists_cirGaussianMassPriceProfile_bound ha hb T
  exact ⟨fun t => isCIRProbabilityReference_gaussian hν hr hb (a*t.val).toNNReal,
    fun t => (contDiff_cirGaussianMassPriceProfile hb a t.val).continuous,
    fun x => (continuous_cirGaussianMassPriceProfile hb a x).comp continuous_subtype_val,
    B,hB,fun t x => (h t x).1⟩

end DufetelleMath.MathematicalFinance
