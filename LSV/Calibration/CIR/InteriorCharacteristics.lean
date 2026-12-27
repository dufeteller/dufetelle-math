/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorTotal

/-!
# Variance and mixed characteristics for the localized equation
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
variable {P : Parameters} {D : Market} {n : ℕ} {s X Y : ℝ}

open ProbabilityTheory
variable {F G : Point → Cell → ℝ} {Q : Kernel ℝ Cell} [IsMarkovKernel Q]


structure Dynamics (D : Market) where
  M : Cell → ℝ
  measurable : Measurable M

def gap (D : Market) := (1-D.cap)/2

theorem gap_pos (D : Market) : 0 < gap D := half_pos (sub_pos.mpr D.strict)

theorem gap_eq (D : Market) : 1-2*gap D = D.cap := by unfold gap; ring

theorem cap_nonneg (D : Market) : 0 ≤ D.cap :=
  (abs_nonneg _).trans (D.bound 0 ⟨le_rfl,D.pos.le⟩ 0)

theorem gap_le (D : Market) : 2*gap D ≤ 1 := by linarith [gap_eq D,cap_nonneg D]

namespace Dynamics
variable (J : Dynamics D) {p : Point}

def a (p : Point) := variance D p.1 p.2.1 p.2.2 (J.M (p.1,p.2.1))
def b (p : Point) := cross D p.1 p.2.1 p.2.2 (J.M (p.1,p.2.1))
def good (p : Point) := p.1 ∈ Ioc 0 D.T ∧ 0 < p.2.2 ∧ 0 ≤ J.M (p.1,p.2.1)

theorem ma : Measurable J.a :=
  ((D.H.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (measurable_snd.comp measurable_snd)).div
    (J.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

theorem mb : Measurable J.b :=
  (D.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul J.ma.sqrt

theorem an (hp : J.good p) : 0 ≤ J.a p :=
  div_nonneg (mul_nonneg (D.H.positive.le.trans
    (D.H.bounds _ (Ioc_subset_Icc_self hp.1) _).1) hp.2.1.le) hp.2.2

theorem corr (hp : J.good p) : J.b p^2 ≤ D.cap^2*J.a p := by
  change (D.ρ (p.1,p.2.1)*√(J.a p))^2 ≤ _
  rw [mul_pow,sq_sqrt (J.an hp)]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((D.bound _
    (Ioc_subset_Icc_self hp.1) _).trans (le_abs_self _))) (J.an hp)

theorem bs (hp : J.good p) : J.b p^2 ≤ J.a p := by
  refine (J.corr hp).trans (mul_le_of_le_one_left (J.an hp) ?_)
  nlinarith [D.strict,cap_nonneg D]

def r (p : Point) := |p.1| + |p.1*J.a p| + |p.1*J.b p|
def m (p : Point) := 1 + J.r p

theorem rp (p : Point) : 0 ≤ J.r p := by unfold r; positivity
theorem one (p : Point) : 1 ≤ J.m p := le_add_of_nonneg_right (J.rp p)
theorem rm (p : Point) : J.r p ≤ J.m p := le_add_of_nonneg_left zero_le_one

theorem r_bound (hp : J.good p) :
    p.1*(1+J.a p) ≤ J.r p ∧ J.r p ≤ 2*p.1*(1+J.a p) := by
  have ht := hp.1.1.le
  have ha := J.an hp
  have hb : |J.b p| ≤ 1+J.a p := by
    rw [abs_le]
    constructor <;> nlinarith [J.bs hp,sq_nonneg (J.b p-1),sq_nonneg (J.b p+1)]
  unfold r
  rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg ha]
  constructor
  · linarith only [mul_nonneg ht (abs_nonneg (J.b p))]
  linarith only [mul_le_mul_of_nonneg_left hb ht]

theorem meas_r : Measurable J.r := by
  have hma := J.ma
  have := J.mb
  unfold r
  fun_prop

theorem time : Dom J.r (fun p _ => p.1) :=
  Dom.scalar measurable_fst fun p => by simp only [Real.norm_eq_abs,r]; grind [abs_nonneg]

theorem vol : Dom J.r (fun p _ => p.1*J.a p) :=
  Dom.scalar (measurable_fst.mul J.ma) fun p => by
    simp only [Real.norm_eq_abs,r]; grind [abs_nonneg]

theorem mixed : Dom J.r (fun p _ => p.1*J.b p) :=
  Dom.scalar (measurable_fst.mul J.mb) fun p => by
    simp only [Real.norm_eq_abs,r]; grind [abs_nonneg]

end Dynamics

theorem Dom.relax {J : Dynamics D} (h : Dom J.r F) : Dom J.m F := by
  obtain ⟨A,ha,hA⟩ := h.bound
  exact ⟨h.meas,h.cont,A,ha,fun p z => (hA ..).trans (mul_le_mul_of_nonneg_left (J.rm p) ha)⟩

end InteriorDensity


end
end LSV.Calibration.CIR
