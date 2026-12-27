/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FisherDominance

/-!
# The integrated cost is independent of the mollification radius
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)


include H hQ in
theorem source_sections :
    ∀ᵐ t ∂times d.T, Integrable (fun y => source q (t,y)) (Q t : Measure ℝ) := by
  have hh := fourth_moment H q hQ
  have hi := (Measure.integrable_compProd_iff hh.aestronglyMeasurable).mp hh
  filter_upwards [hi.1,ae_restrict_mem measurableSet_Ioc] with t ht hs
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (sq_pos_of_pos hs.1).ne') _).mp ht

def bill (κ B : ℝ) (b : Field) (q : PriceDensity T Q) (hQ : Continuous Q) :=
  (∫ z, b z ∂occupation T Q hQ) +
    ((1+(κ/2+2/κ))*fee κ B) *
      ((1+∫ x, extra x) * (∫ z, z.1^2 * source q z ∂occupation T Q hQ))

def spending (δ κ B : ℝ) (b : Field) (q : PriceDensity T Q) :=
  cost κ (averageLaw Q (kernel δ) b) (fun z => fee κ B * expense δ q z)

theorem weighted_average (δ : ℝ) (q : PriceDensity T Q) (z : ℝ × ℝ) :
    averageLaw Q (shell δ) (fun z => z.1^2*source q z) z = z.1^2*expense δ q z := by
  unfold expense averageLaw scalarMeasureConvolution
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm ..)

include H in
theorem total (hδ : 0 < δ) (κ B : ℝ) {b : Field} (hb : Bdd b) :
    Integrable (spending δ κ B b q) (plane d.T) ∧
      (∫ z, spending δ κ B b q z ∂plane d.T) = bill κ B b q hQ.1 := by
  obtain ⟨hi,hp⟩ := average_integral (T := d.T) hQ.1 (kernel_smooth δ).continuous.measurable
    (kernel_integrable hδ) hb.meas (hb.integrable measurable_id)
  obtain ⟨hj,he⟩ := average_integral (f := fun z => z.1^2 * source q z) hQ.1 (shell_continuous δ).measurable (shell_mass hδ).1
    ((measurable_fst.pow_const 2).mul (source_measurable q)) (fourth_moment H q hQ)
  let A := (1+(κ/2+2/κ))*fee κ B
  have hh : spending δ κ B b q = fun z =>
      averageLaw Q (kernel δ) b z + A*averageLaw Q (shell δ) (fun w => w.1^2*source q w) z := by
    funext z
    rw [weighted_average]
    unfold spending cost A
    ring
  simp only [hh]
  rw [integral_add hi (hj.const_mul A),integral_const_mul,he,hp,kernel_mass hδ,
    (shell_mass hδ).2,one_mul]
  exact ⟨hi.add (hj.const_mul _),rfl⟩

end Fisher

end
end LSV.Calibration.CIR
