/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorProbe

/-!
# Integration by parts for fibrewise classical derivatives and interior probes
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


open LSV.Interval (Cylinder Model)
namespace Probe
variable {D : Market} {i : Axis} (g : Probe D i)

theorem endpoints :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ ∀ z : Cylinder,
      (z.1.2 ∉ Ioo (-R) R ∨ z.2 ∉ Ioo r R) → g.f z = 0 ∧ g.df z = 0 := by
  obtain ⟨a,A,ha,_,ha',hs⟩ := g.left.support
  obtain ⟨b,B,hb,_,hb',ht⟩ := g.right.support
  let r := min a b / 2
  let R := max A B + 1
  have hr : r < min a b := half_lt_self (lt_min ha hb)
  have he : max A B < R := lt_add_one _
  have hx := (le_max_left A B).trans_lt he
  have hy := (le_max_right A B).trans_lt he
  refine ⟨r,R,half_pos (lt_min ha hb),
    (hr.trans_le (min_le_left _ _)).trans (ha'.trans_lt hx),fun z hz => ?_⟩
  have hu {s S : ℝ} (h : r < s) (h' : S < R) : z ∉ D.box s S := by
    intro hh
    rcases hz with hz|hz
    · exact hz ⟨(neg_lt_neg h').trans_le hh.1.2.1,hh.1.2.2.trans_lt h'⟩
    exact hz ⟨h.trans_le hh.2.1,hh.2.2.trans_lt h'⟩
  exact ⟨Function.support_subset_iff'.mp hs z (hu (hr.trans_le (min_le_left _ _)) hx),
    Function.support_subset_iff'.mp ht z (hu (hr.trans_le (min_le_right _ _)) hy)⟩

private theorem line {a b : ℝ} (hab : a ≤ b) {J : Set ℝ} (hJ : Ioc a b ⊆ J)
    {f u v : ℝ → ℝ} (hf : ∀ x ∉ Ioo a b, f x = 0 ∧ v x = 0)
    (hd : ∀ x ∈ Icc a b, HasDerivAt (fun z => u z*f z) (v x) x)
    (hi : IntegrableOn v J) : (∫ x in J, v x) = 0 := by
  have he := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict J)
    (s := Ioc a b) (f := v) (fun x hx => (hf x (fun h => hx (Ioo_subset_Ioc_self h))).2)
  rw [Measure.restrict_restrict_of_subset hJ] at he
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hi.mono_set hJ)
  rw [← he,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hd x (Ioo_subset_Icc_self hx)) hj,
    (hf b (fun h => (lt_irrefl b) h.2)).1,(hf a (fun h => (lt_irrefl a) h.1)).1]
  ring

theorem parts (P : Parameters) {u v : Cylinder → ℝ} (hd : i.Derivative D u v)
    (hi : Integrable (fun z => v z*g.f z) (D.model P).cylinder)
    (hj : Integrable (fun z => u z*g.df z) (D.model P).cylinder) :
    (∫ z, v z*g.f z ∂(D.model P).cylinder) = -(∫ z, u z*g.df z ∂(D.model P).cylinder) := by
  obtain ⟨r,R,hr,hr',he⟩ := g.endpoints
  let G (z : Cylinder) := v z*g.f z + u z*g.df z
  have hG : Integrable G (D.model P).cylinder := hi.fun_add hj
  rw [← add_eq_zero_iff_eq_neg,← integral_add hi hj,← (Model.spatial_mass_integral hG).2]
  apply integral_eq_zero_of_ae
  filter_upwards [(D.model P).slice_integrable hG,(D.model P).ae_clock] with t ht ht'
  let s : D.Time := ⟨t,ht'⟩
  unfold Model.spatialMass
  cases i with
  | price =>
    rw [integral_prod_symm _ ht]
    apply integral_eq_zero_of_ae
    filter_upwards [ht.prod_left_ae,ae_restrict_mem measurableSet_Ioi] with y hi' hy
    have hu : IntegrableOn (fun x => G ((t,x),y)) univ := by rwa [integrableOn_univ]
    rw [← setIntegral_univ]
    refine line (f := fun x => g.f ((t,x),y)) (u := fun x => u ((t,x),y))
      (show -R ≤ R by linarith) (subset_univ _) ?_ ?_ hu
    · intro x hx
      obtain ⟨ha,hb⟩ := he ((t,x),y) (Or.inl hx)
      simp [ha,hb,Model.slice,G]
    intro x _
    exact (hd s x y hy).mul (g.derivative s x y hy)
  | factor =>
    rw [integral_prod _ ht]
    apply integral_eq_zero_of_ae
    filter_upwards [ht.prod_right_ae] with x hi'
    refine line (f := fun y => g.f ((t,x),y)) (u := fun y => u ((t,x),y))
      hr'.le (fun y hy => hr.trans hy.1) ?_ ?_ hi'
    · intro y hy
      obtain ⟨ha,hb⟩ := he ((t,x),y) (Or.inr hy)
      simp [ha,hb,Model.slice,G]
    intro y hy
    exact (hd s x y (hr.trans_le hy.1)).mul (g.derivative s x y (hr.trans_le hy.1))

end Probe

end
end LSV.Calibration.CIR
