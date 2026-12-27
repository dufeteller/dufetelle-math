/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogCover

/-!
# Uniform integral bounds for the local score budget over a weighted time law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}


def plane (τ : Measure ℝ) := τ.prod (volume : Measure ℝ)
def law (τ : Measure ℝ) (Q : ℝ × ℝ → ℝ) :=
  (plane τ).withDensity (fun z => ENNReal.ofReal (Q z))
def slab (I : Set ℝ) : Set (ℝ × ℝ) := {z | z.1 ∈ I}
def row (Q : ℝ × ℝ → ℝ) (t x : ℝ) := Q (t,x)
def bill (r : ℝ) (Q E : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  E z/Q z + localMass (row E z.1) r z.2/localMass (row Q z.1) (r/2) z.2

structure Model (I : Set ℝ) (Q E : ℝ × ℝ → ℝ) : Prop where
  interior : IsOpen I
  qm : Measurable Q
  em : Measurable E
  qc : ContinuousOn Q (slab I)
  ec : ContinuousOn E (slab I)
  pos : ∀ z ∈ slab I, 0 < Q z
  dom : ∀ z ∈ slab I, Q z ≤ E z

theorem meas_mass (r : ℝ) (hm : Measurable Q) :
    Measurable (fun z : ℝ × ℝ => localMass (row Q z.1) r z.2) := by
  let G := fun w : (ℝ × ℝ) × ℝ => if |w.2-w.1.2| ≤ r then Q (w.1.1,w.2) else 0
  have hh : Measurable G := Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (hm.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_const
  simp_rw [local_eq]
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

namespace Model
variable (A : Model I Q E)
include A

theorem continuous {t : ℝ} (ht : t ∈ I) : Continuous (row Q t) ∧ Continuous (row E t) := by
  have hm : MapsTo (fun x : ℝ => (t,x)) univ (slab I) := fun _ _ => ht
  exact ⟨continuousOn_univ.mp
    (A.qc.comp (continuous_const.prodMk continuous_id).continuousOn hm),
    continuousOn_univ.mp
    (A.ec.comp (continuous_const.prodMk continuous_id).continuousOn hm)⟩

theorem cost_pos (hz : z ∈ slab I) : 0 < E z := (A.pos z hz).trans_le (A.dom z hz)

theorem lower (hr : 0 < r) (hz : z ∈ slab I) : 1 ≤ bill r Q E z := by
  have hh := A.continuous (t := z.1) hz
  exact (one_le_div (A.pos z hz)).mpr (A.dom z hz) |>.trans
    (le_add_of_nonneg_right (div_nonneg
      (local_pos hr hh.2 (fun x => A.cost_pos (z := (z.1,x)) hz) _).le
      (local_pos (half_pos hr) hh.1 (fun x => A.pos (z.1,x) hz) _).le))

theorem row_bound (hr : 0 < r) {t : ℝ} (ht : t ∈ I) (hi : Integrable (row E t)) :
    Integrable (fun x => Q (t,x)*bill r Q E (t,x)) ∧
    (∫ x, Q (t,x)*bill r Q E (t,x)) ≤ 5*(∫ x, E (t,x)) := by
  have hh := A.continuous ht
  obtain ⟨hj,hb⟩ := weighted hr hh.1 (fun x => A.pos (t,x) ht) hh.2.measurable
    (fun x => (A.cost_pos (z := (t,x)) ht).le) hi
  have he : (fun x => Q (t,x)*bill r Q E (t,x)) =
      (fun x => row E t x+densityRatio (row Q t) r x*localMass (row E t) r x) := by
    funext x
    simp only [bill,mul_add,mul_div_cancel₀ _ (A.pos (t,x) ht).ne',densityRatio,row]
    ring
  rw [he,integral_add hi hj]
  exact ⟨hi.add hj,by unfold row at *; linarith⟩

variable [SFinite τ]

omit A [SFinite τ] in
theorem dates (hτ : ∀ᵐ t ∂τ, t ∈ I) : ∀ᵐ z ∂plane τ, z ∈ slab I :=
  Measure.quasiMeasurePreserving_fst.ae hτ

omit [SFinite τ] in
theorem transfer (hτ : ∀ᵐ t ∂τ, t ∈ I) (f : ℝ × ℝ → ℝ) :
    (Integrable f (law τ Q) ↔ Integrable (fun z => Q z*f z) (plane τ)) ∧
    (∫ z, f z ∂law τ Q) = ∫ z, Q z*f z ∂plane τ := by
  have hm := A.qm.aemeasurable (μ := plane τ)
  have hn := (dates hτ).mono fun z hz => (A.pos _ hz).le
  rw [law,integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),integral_withDensity_ofReal _ _ hm hn]
  refine ⟨integrable_congr ?_,rfl⟩
  filter_upwards [hn] with z hz
  simp only [smul_eq_mul,ENNReal.toReal_ofReal hz]

theorem average (hτ : ∀ᵐ t ∂τ, t ∈ I) (hr : 0 < r) (hi : Budget (plane τ) E K) :
    Budget (law τ Q) (bill r Q E) (5*K) := by
  have hm : Measurable (fun z => Q z*bill r Q E z) :=
    A.qm.mul ((A.em.div A.qm).add ((meas_mass _ A.em).div (meas_mass _ A.qm)))
  have hh := (hτ.and hi.integrable.prod_right_ae).mono fun t ht => A.row_bound hr ht.1 ht.2
  have hg : Integrable (fun z => Q z*bill r Q E z) (plane τ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨hh.mono fun _ h => h.1,?_⟩
    refine (hi.integrable.integral_prod_left.const_mul 5).mono_nonneg
      hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    filter_upwards [hτ,hh] with t ht he
    have hu (x : ℝ) := mul_nonneg (A.pos (t,x) ht).le
      (zero_le_one.trans (A.lower (z := (t,x)) hr ht))
    simp_rw [Real.norm_of_nonneg (hu _)]
    exact he.2
  obtain ⟨he,hf⟩ := A.transfer hτ (bill r Q E)
  refine ⟨he.mpr hg,?_⟩
  rw [hf,plane,integral_prod _ hg]
  apply (integral_mono_ae hg.integral_prod_left (hi.integrable.integral_prod_left.const_mul 5)
    (hh.mono fun _ h => h.2)).trans
  rw [integral_const_mul,← integral_prod E hi.integrable]
  exact mul_le_mul_of_nonneg_left hi.upper (by norm_num)

end Model

end LogApprox
end
end LSV.Calibration.CIR
