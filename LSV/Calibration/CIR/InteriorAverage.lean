/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorDom

/-!
# Continuity, differentiation and integration of the averaged fields
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open Tensor (Regular)
open FirstMoment.Young (coordinate view)
variable {P : Parameters} {D : Market} {n : ℕ} {a s X Y : ℝ}

open ProbabilityTheory
variable {m : Point → ℝ} {F G : Point → Cell → ℝ} {Q : Kernel ℝ Cell} [IsMarkovKernel Q]


def avg (Q : Kernel ℝ Cell) (F : Point → Cell → ℝ) (p : Point) :=
  ∫ b, F (p.1,b) p.2 ∂Q p.1

abbrev sliceInt (Q : Kernel ℝ Cell) (m : Point → ℝ) (t : ℝ) :=
  Integrable (fun b => m (t,b)) (Q t)

def Control (T K : ℝ) (Q : Kernel ℝ Cell) (m : Point → ℝ) :=
  ∀ᵐ t ∂times T, sliceInt Q m t ∧ (∫ b, m (t,b) ∂Q t) ≤ K

namespace Dom

theorem avg_meas (h : Dom m F) (Q : Kernel ℝ Cell) [IsMarkovKernel Q] :
    Measurable (avg Q F) := by
  have hh : Measurable (fun z : Point × Cell => F (z.1.1,z.2) z.1.2) :=
    h.meas.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  exact (hh.stronglyMeasurable.integral_kernel_prod_right'
    (κ := Q.comap Prod.fst measurable_fst)).measurable

omit [IsMarkovKernel Q] in
theorem int (h : Dom m F) (hi : sliceInt Q m t) (z : Cell) :
    Integrable (fun b => F (t,b) z) (Q t) := by
  obtain ⟨A,ha,hA⟩ := h.bound
  exact (hi.const_mul A).mono'
    (h.meas.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun b => hA (t,b) z)

omit [IsMarkovKernel Q] in
theorem avg_cont (h : Dom m F) (hi : sliceInt Q m t) :
    Continuous (fun z => avg Q F (t,z)) := by
  obtain ⟨A,ha,hA⟩ := h.bound
  exact continuous_of_dominated (F := fun z b => F (t,b) z)
    (bound := fun b => A*m (t,b))
    (fun z => (h.int hi z).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => hA ..) (hi.const_mul A)
    (ae_of_all _ fun _ => h.cont _)

omit [IsMarkovKernel Q] in
theorem diff (h : Dom m F) (k : Dom m G) (hi : sliceInt Q m t)
    (r : ℝ → Cell) (hd : ∀ b x, HasDerivAt (fun y => F (t,b) (r y)) (G (t,b) (r x)) x)
    (x : ℝ) :
    HasDerivAt (fun y => avg Q F (t,r y)) (avg Q G (t,r x)) x := by
  obtain ⟨A,ha,hA⟩ := k.bound
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u b => F (t,b) (r u)) (F' := fun u b => G (t,b) (r u))
    (μ := Q t) (bound := fun b => A*m (t,b)) (s := univ) (x₀ := x) univ_mem
    (Eventually.of_forall (fun u => (h.int hi (r u)).aestronglyMeasurable))
    (h.int hi (r x)) (k.int hi (r x)).aestronglyMeasurable
    (ae_of_all _ (fun b u _ => hA ..)) (hi.const_mul A)
    (ae_of_all _ (fun b u _ => hd b u))).2

omit [IsMarkovKernel Q] in
theorem avg_bound (h : Dom m F) (hc : Control T K Q m) (R : ℝ) :
    ∃ B, ∀ᵐ p ∂slab T R, ‖avg Q F p‖ ≤ B := by
  obtain ⟨A,ha,hA⟩ := h.bound
  refine ⟨A*K,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ t ∂times T, _ from hc)] with p hp
  obtain ⟨hi,hb⟩ := hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb ha)
  rw [← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono
    (h.int hi p.2).norm (hi.const_mul A) (fun _ => hA ..))

theorem avg_int (h : Dom m F) (hc : Control T K Q m) :
    Integrable (avg Q F) (slab T R) := by
  obtain ⟨B,hB⟩ := h.avg_bound hc R
  exact (integrable_const B).mono' (h.avg_meas Q).aestronglyMeasurable hB

theorem pair_int (h : Dom m F) (k : Dom m G) (hc : Control T K Q m) :
    Integrable (fun p => avg Q F p*avg Q G p) (slab T R) := by
  obtain ⟨B,hB⟩ := h.avg_bound hc R
  exact (k.avg_int hc).bdd_mul (h.avg_meas Q).aestronglyMeasurable hB

end Dom

end InteriorDensity


end
end LSV.Calibration.CIR
