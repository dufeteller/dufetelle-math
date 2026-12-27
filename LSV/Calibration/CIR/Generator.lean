/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Model
import LSV.Calibration.CIR.SizeBias

/-!
# Conditional CIR generator at finite rank with Borel correlation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

open V5 (Regular dx dy priceTest factorTest)
open scoped BoundedContinuousFunction
variable (D : Market) (m : ℕ)

abbrev Site := V5.Inputs (D.data A.P) ι

def point (z : A.Site D) : Inputs ι := (D.temp m z.1,z.2)

omit [Fintype ι] in
theorem point_continuous : Continuous (A.point D m) :=
  ((D.temp_continuous m).comp continuous_fst).prodMk continuous_snd

theorem regular_const (c : ℝ) : Regular (fun _ : A.Site D => c) :=
  ⟨measurable_const,fun _ _ => continuous_const,fun _ => ⟨‖c‖+1,by positivity,
    fun _ _ => le_add_of_nonneg_right zero_le_one⟩⟩

theorem regular_M : Regular (fun z : A.Site D => A.M (A.point D m z)) := by
  have hc := A.M_continuous.comp (A.point_continuous D m)
  refine ⟨hc.measurable,fun t x => hc.comp (continuous_const.prodMk
    (continuous_id.prodMk continuous_const)),fun R => ?_⟩
  obtain ⟨B,hB,h⟩ := A.M_bound (D.T^m) R
  refine ⟨B,hB,fun z hz => ?_⟩
  rw [Real.norm_of_nonneg (A.M_pos _).le]
  exact h _ (D.temp_bound m z.1) hz

theorem regular_tilt (f : ℝ × ℝ →ᵇ ℝ) :
    Regular (fun z : A.Site D => A.tilt f (A.point D m z)) := by
  have hc := (A.tilt_continuous f).comp (A.point_continuous D m)
  exact ⟨hc.measurable,fun t x => hc.comp (continuous_const.prodMk
    (continuous_id.prodMk continuous_const)),fun _ => ⟨‖f‖+1,by positivity,
      fun z _ => (A.tilt_bound _ _).trans (le_add_of_nonneg_right zero_le_one)⟩⟩

theorem regular_mean (f : ℝ × ℝ →ᵇ ℝ) :
    Regular (fun z : A.Site D => A.mean f (A.point D m z)) := by
  have hc := (A.mean_continuous f).comp (A.point_continuous D m)
  exact ⟨hc.measurable,fun t x => hc.comp (continuous_const.prodMk
    (continuous_id.prodMk continuous_const)),fun _ => ⟨‖f‖+1,by positivity,
      fun z _ => (A.mean_bound _ _).trans (le_add_of_nonneg_right zero_le_one)⟩⟩

theorem regular_ρ : Regular (fun z : A.Site D => D.ρ (z.1,z.2.2)) :=
  ⟨D.measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_snd.comp measurable_snd)),fun t x => continuous_const (y := D.ρ (t,x)),fun _ =>
    ⟨1,one_pos,fun z _ => (D.bound _ (Ioc_subset_Icc_self z.1.2) z.2.2).trans D.strict.le⟩⟩

/-- Each multiplication by the conditional mean cancels a size bias.
The mixed coefficient in this representation is ρσ√(aM). -/
def generator (φ : smoothCompactTests) (z : A.Site D) :=
  let w := A.point D m z
  let a := D.a (z.1,z.2.2)
  A.P.κ*A.P.θ * A.mean (boundedTest (dy φ)) w +
  (-A.P.κ) * A.M w * A.tilt (boundedTest (dy φ)) w +
  A.P.σ^2 * A.M w * A.tilt (factorTest φ) w +
  a * A.tilt (priceTest φ) w +
  D.ρ (z.1,z.2.2) * A.P.σ * √(a * A.M w) * A.tilt (boundedTest (dy (dx φ))) w

theorem generator_regular (φ : smoothCompactTests) : Regular (A.generator D m φ) := by
  have ha := (D.target A.P).regular (ι := ι)
  have hM := A.regular_M D m
  have hk := (A.regular_const D (A.P.κ*A.P.θ)).mul (A.regular_mean D m (boundedTest (dy φ)))
  have hb := ((A.regular_const D (-A.P.κ)).mul hM).mul (A.regular_tilt D m (boundedTest (dy φ)))
  have hσ := ((A.regular_const D (A.P.σ^2)).mul hM).mul (A.regular_tilt D m (factorTest φ))
  have hp := ha.mul (A.regular_tilt D m (priceTest φ))
  have hz := (((A.regular_ρ D).mul (A.regular_const D A.P.σ)).mul (ha.mul hM).sqrt).mul
    (A.regular_tilt D m (boundedTest (dy (dx φ))))
  exact (((hk.add hb).add hσ).add hp).add hz

end Stage

end
end LSV.Calibration.CIR
