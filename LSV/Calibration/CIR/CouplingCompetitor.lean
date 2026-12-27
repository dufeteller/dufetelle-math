/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingSlice

/-!
# Every absolutely continuous approximation pays the same lower bound
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open Layer (gamma shrink gamma_pos)
open Wave (base base_pos cut cut_range)
namespace Coupling
variable {ν δ a b d s r t x y p B K : ℝ}

variable (hν : ν ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)

variable (hd : small d) (hu : t ∈ dates d)

variable {g : Field}


def paid (ν : ℝ) (g : Field) (z : Pt) :=
  base z * M ν z.1 z.2 * deviation ν g z

def loss (ν : ℝ) (g : Field) := ∫ z, paid ν g z ∂area
def effort (g : Field) := ∫ z, slope g z^2 ∂area

structure Competitor (ν : ℝ) (g : Field) : Prop where
  measurable : Measurable g
  ac : ∀ᵐ t ∂volume.restrict times, AbsolutelyContinuousOnInterval (fun x => g (t,x)) (-1) 1
  approx : Integrable (paid ν g) area
  derivative : Integrable (fun z => slope g z^2) area

def Approximable (ν : ℝ) : Prop :=
  ∃ G : ℕ → Field, (∀ n, Competitor ν (G n)) ∧
    Tendsto (fun n => loss ν (G n)*(1+effort (G n))) atTop (𝓝 0)

theorem effort_nonneg (g : Field) : 0 ≤ effort g := integral_nonneg (fun _ => sq_nonneg _)

include hν

theorem paid_lower (hb : 0 < b) (hB : ∀ z ∈ strip, b ≤ base z)
    (g : Field) {z : Pt} (hz : z ∈ strip) :
    (b*(ν/2)) * deviation ν g z ≤ paid ν g z := by
  have ht := (on_strip hz).1
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hB _ hz) (M_range hν ht z.2).1
    (half_pos hν.1).le (hb.trans_le (hB _ hz)).le) (sq_nonneg _)

theorem deviation_bound (hg : Competitor ν g) (hb : 0 < b) (hB : ∀ z ∈ strip, b ≤ base z) :
    Integrable (deviation ν g) area ∧
    (∫ z, deviation ν g z ∂area) ≤ loss ν g / (b*(ν/2)) := by
  have hc := mul_pos hb (half_pos hν.1)
  have he : ∀ᵐ z ∂area, ‖deviation ν g z‖ ≤ paid ν g z / (b*(ν/2)) := by
    filter_upwards [ae_restrict_mem compact.measurableSet] with z hz
    rw [Real.norm_of_nonneg (show 0 ≤ deviation ν g z from sq_nonneg _),le_div_iff₀ hc,mul_comm]
    exact paid_lower hν hb hB g hz
  have hi := hg.approx.div_const (b*(ν/2))
  refine ⟨hi.mono' (((coefficient_meas ν).sub hg.measurable).pow_const 2).aestronglyMeasurable he,?_⟩
  have hh := norm_integral_le_of_norm_le hi he
  rw [Real.norm_eq_abs,integral_div] at hh
  exact (le_abs_self _).trans hh

include hd

theorem rectangle_lower (hs : 8*drift ν*d^2 ≤ contrast ν)
    (hg : Competitor ν g) (hi : Integrable (bill ν d g) area) :
    4*signal ν^2*d^3 ≤ ∫ z, bill ν d g z ∂area := by
  have hj : IntegrableOn (bill ν d g) (rect d) :=
    IntegrableOn.mono_set (show IntegrableOn (bill ν d g) strip volume from hi) (substrip hd)
  have hk := setIntegral_mono_set (show IntegrableOn (bill ν d g) strip volume from hi)
    (ae_of_all _ fun z => by unfold bill deviation; positivity) (ae_of_all _ fun _ hz => substrip hd hz)
  have ht₀ : dates d ⊆ times := fun t ht' =>
    ⟨by linarith [(active_dates hd ht').1.1],(active_dates hd ht').1.2.le⟩
  have ha := ae_mono (Measure.restrict_mono ht₀ (le_refl volume)) hg.ac
  change Integrable (bill ν d g) ((volume.prod volume).restrict (dates d ×ˢ segment d)) at hj
  rw [← Measure.prod_restrict] at hj
  have : IsFiniteMeasure (volume.restrict (dates d)) := by unfold dates; infer_instance
  have hh := integral_mono_ae (integrable_const (4*signal ν^2*d^2)) hj.integral_prod_left (by
    filter_upwards [ha,hj.prod_right_ae,ae_restrict_mem
      (show MeasurableSet (dates d) from measurableSet_Icc)] with t ht' hu' ht''
    exact slice_lower hν hd ht'' hs ht' hu')
  rw [setIntegral_const,dates_length hd,smul_eq_mul,← integral_prod _ hj,Measure.prod_restrict] at hh
  exact le_trans (le_of_eq (by ring : 4*signal ν^2*d^3 = d*(4*signal ν^2*d^2))) (hh.trans hk)

theorem tradeoff (hs : 8*drift ν*d^2 ≤ contrast ν) (hg : Competitor ν g)
    (hb : 0 < b) (hB : ∀ z ∈ strip, b ≤ base z) :
    4*signal ν^2*d^3 ≤ loss ν g / (b*(ν/2)) + 256*(d^3)^2 * effort g := by
  obtain ⟨hi,hj⟩ := deviation_bound hν hg hb hB
  have hu := rectangle_lower hν hd hs hg (hi.add (hg.derivative.const_mul _))
  unfold bill at hu
  rw [integral_add hi (hg.derivative.const_mul _),integral_const_mul] at hu
  exact hu.trans (add_le_add hj le_rfl)

end Coupling

end
end LSV.Calibration.CIR
