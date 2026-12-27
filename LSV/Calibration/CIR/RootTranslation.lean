/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Window

/-!
# Local quadratic translation estimate for the size-biased roots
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

variable (t : Ioi (0:ℝ)) (v : ι → ℝ)

def rootMove (r d x : ℝ) :=
  (A.slice (t,v,x)).rootDistance (A.slice (t,v,x+d)) r

theorem h_measurable : Measurable (fun z : ℝ × ℝ => (A.slice (t,v,z.1)).h z.2) := by
  have hm : Measurable (fun z : ℝ × ℝ => A.M (t,v,z.1)) :=
    A.M_continuous.measurable.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_fst))
  exact ((measurable_snd.mul (A.fibre_measurable t v)).div hm).sqrt

theorem rootMove_measurable (r d : ℝ) : Measurable (A.rootMove t v r d) := by
  have h := A.h_measurable t v
  have hh := (h.sub (h.comp ((measurable_fst.add_const d).prodMk measurable_snd))).pow_const
    (2:ℕ)
  have he := hh.indicator (measurable_snd (measurableSet_Ici (a := r)))
  have hi := (he.stronglyMeasurable.integral_prod_right' (ν := ray)).measurable.sqrt
  simp only [Function.comp_def,indicator,mem_preimage] at hi
  exact hi

theorem root_translation {r a b d : ℝ} (hr : 0 < r) (hab : a ≤ b) (hd : d ∈ Icc 0 1)
    (hi : IntegrableOn (fun x => A.X (t,v,x)) (Ioc a (b+1))) :
    IntegrableOn (fun x => A.rootMove t v r d x ^ 2) (Ioc a b) ∧
    4*A.U.mode.w r*(∫ x in Ioc a b, A.rootMove t v r d x ^ 2) ≤
      d^2 * (∫ x in Ioc a (b+1), A.X (t,v,x)) := by
  have hm : Measurable (fun x => A.X (t,v,x)) :=
    A.measurable_X.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  obtain ⟨hj,hh⟩ := Window.sliding hab hd hm (fun x => A.X_nonneg _) hi
  have hw : 0 < 4*A.U.mode.w r := mul_pos (by norm_num) (A.U.mode.bounds hr).1
  have he : ∀ᵐ x ∂volume.restrict (Ioc a b),
      4*A.U.mode.w r*A.rootMove t v r d x ^ 2 ≤ d*∫ z in Ioc x (x+d), A.X (t,v,z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hs : Ioc x (x+d) ⊆ Ioc a (b+1) := Ioc_subset_Ioc hx.1.le (add_le_add hx.2 hd.2)
    simpa only [rootMove,add_sub_cancel_left] using A.root_motion t v hr
      (le_add_of_nonneg_right hd.1) (hi.mono_set hs)
  have hk : IntegrableOn (fun x => A.rootMove t v r d x ^ 2) (Ioc a b) := by
    refine ((hj.const_mul d).div_const (4*A.U.mode.w r)).mono'
      ((A.rootMove_measurable t v r d).pow_const (2:ℕ)).aestronglyMeasurable ?_
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _),le_div_iff₀' hw]
    exact hx
  have hl := integral_mono_ae (hk.const_mul _) (hj.const_mul _) he
  rw [integral_const_mul,integral_const_mul] at hl
  exact ⟨hk,hl.trans ((mul_le_mul_of_nonneg_left hh hd.1).trans_eq (by ring))⟩

end Stage

end
end LSV.Calibration.CIR
