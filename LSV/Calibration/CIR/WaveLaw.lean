/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveTests

/-!
# A probability density on every slice of the perturbed Gaussian
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

namespace Frequency
variable (F : Frequency)

variable {Q R : ℝ → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}


theorem probability {k : ℝ → ℝ} (h : SliceLaw μ k) :
    Integrable k ∧ (∫ x, k x) = 1 := by
  have he : (∫ x, k x) = 1 := by simpa using (h.integral (fun _ => 1)).symm
  exact ⟨Classical.byContradiction fun hn => zero_ne_one ((integral_undef hn).symm.trans he),he⟩

theorem mass_int (t : ℝ) : Integrable (fun x => F.mass (t,x)) :=
  (F.mass_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (F.mass_compact t)

theorem slice (ha : Admissible F.mass F.velocity s a) (ht : t ∈ Icc (0:ℝ) 1)
    (h : SliceLaw μ (fun x => base (t,x))) :
    ∃ ν : ProbabilityMeasure ℝ, SliceLaw ν (fun x => density F.mass a (t,x)) := by
  let k (x : ℝ) := density F.mass a (t,x)
  have hm : Measurable k := h.meas.add (measurable_const.mul
    (F.mass_cont.measurable.comp (measurable_const.prodMk measurable_id)))
  obtain ⟨hi,hp⟩ := probability h
  have hj : Integrable k := hi.fun_add ((F.mass_int t).const_mul a)
  have he : (∫ x, k x) = 1 := by
    unfold k density
    rw [integral_add hi ((F.mass_int t).const_mul a),integral_const_mul,F.mass_zero,hp,mul_zero,add_zero]
  let m := volume.withDensity fun x => ENNReal.ofReal (k x)
  have hh : IsProbabilityMeasure m := by
    constructor
    unfold m
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun x => (ha.law t ht x).le),he,
      ENNReal.ofReal_one]
  exact ⟨⟨m,hh⟩,hm,ha.law _ ht,rfl⟩

theorem correction (h : SliceLaw μ (fun x => base (t,x)))
    (h' : SliceLaw ν (fun x => density F.mass a (t,x))) {k : ℝ → ℝ} (hc : Continuous k)
    (hb : ∃ B, ∀ x, ‖k x‖ ≤ B) :
    (∫ x, k x ∂(ν : Measure ℝ)) = (∫ x, k x ∂(μ : Measure ℝ)) + a*∫ x, F.mass (t,x)*k x := by
  obtain ⟨B,hB⟩ := hb
  have hi := (probability h).1.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hB)
  have hj := (F.mass_int t).mul_bdd hc.aestronglyMeasurable (ae_of_all _ hB)
  rw [h'.integral,h.integral]
  simp only [density,add_mul,mul_assoc]
  rw [integral_add hi (hj.const_mul a),integral_const_mul]

def clamp (t : ℝ) := min 1 (max 0 t)
theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
theorem clamp_id (ht : t ∈ Icc (0:ℝ) 1) : clamp t = t := by
  rw [clamp,max_eq_right ht.1,min_eq_right ht.2]

theorem curve (ha : Admissible F.mass F.velocity s a) (hc : Continuous Q)
    (hq : ∀ t ∈ Icc (0:ℝ) 1, SliceLaw (Q t) (fun x => base (t,x))) :
    ∃ R : ℝ → ProbabilityMeasure ℝ, Continuous R ∧
      ∀ t ∈ Icc (0:ℝ) 1, SliceLaw (R t) (fun x => density F.mass a (t,x)) := by
  choose R hr using fun t => F.slice ha (clamp_mem t) (hq _ (clamp_mem t))
  refine ⟨R,?_,fun t ht => by simpa only [clamp_id ht] using hr t⟩
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro k
  have he (t : ℝ) := F.correction (hq _ (clamp_mem t)) (hr t) k.continuous
    ⟨‖k‖,k.norm_coe_le_norm⟩
  simp_rw [he]
  have hh : Continuous clamp := by unfold clamp; fun_prop
  exact (((ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp hc) k).comp hh).add
    (continuous_const.mul ((pairing F.mass_inside F.mass_cont k.continuous).comp hh))

end Frequency

end Wave
end
end LSV.Calibration.CIR
