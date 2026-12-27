/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Tail

/-!
# Conditional averages of coefficient fields

The bounds hold simultaneously for all positive times, including times
arbitrarily close to zero. Only measurability is required in the price.
-/

open MeasureTheory Set Real Filter
open scoped Topology
open LSV.Interval (Point)
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {ι : Type} [Fintype ι]

structure Growth (P : Potential d) (f : Point → ℝ) : Prop where
  measurable : Measurable f
  bound : ∃ K : ℝ, 0 < K ∧ ∀ w ∈ d.domain, ‖f w‖ ≤ K * P.R (w.1,w.2.2)

abbrev Inputs (d : Data) (ι : Type) := Ioc (0:ℝ) d.T × (ι → ℝ) × ℝ

structure Regular (f : Inputs d ι → ℝ) : Prop where
  measurable : Measurable f
  continuous : ∀ t x, Continuous (fun θ => f (t,θ,x))
  bounded : ∀ M : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ z, ‖z.2.1‖ ≤ M → ‖f z‖ ≤ C

namespace Stage
variable (A : Stage P ι)

def mean (f : Point → ℝ) (z : Inputs d ι) :=
  ∫ y in d.I, (A.atTime z.1).u z.2.1 z.2.2 y * f (z.1,z.2.2,y)

theorem mean_measurable {f : Point → ℝ} (hf : Measurable f) :
    Measurable (A.mean f) := by
  let e (w : Inputs d ι × ℝ) := exp ((A.atTime w.1.1).exponent w.1.2.1 w.1.2.2 w.2)
  have he : Measurable e := by
    have hu := P.mU
    have ht (i : ι) := (A.test i).continuous
    simp only [e,exponent,atTime]
    fun_prop
  have hp : Measurable (fun z : Inputs d ι => (A.atTime z.1).partition z.2.1 z.2.2) :=
    (he.stronglyMeasurable.integral_prod_right' (ν := volume.restrict d.I)).measurable
  have hm : Measurable (fun w : Inputs d ι × ℝ => f (w.1.1,w.1.2.2,w.2)) := by fun_prop
  exact (((he.div (hp.comp measurable_fst)).mul hm).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict d.I)).measurable

variable (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  {f : Point → ℝ} (hf : Growth P f)

include hL hf in
theorem mean_integrable (z : Inputs d ι) :
    IntegrableOn (fun y => (A.atTime z.1).u z.2.1 z.2.2 y * f (z.1,z.2.2,y)) d.I := by
  obtain ⟨K,hK,h⟩ := hf.bound
  obtain ⟨B,C,_,_,he⟩ := A.envelope hL ‖z.2.1‖
  have hm : Measurable (fun y => f (z.1,z.2.2,y)) :=
    hf.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hi := ((((A.atTime z.1).mass z.2.1 z.2.2).1.const_mul B).add
    (P.integrable.const_mul C)).const_mul K
  refine hi.mono' ((((A.atTime z.1).u_meas _ _).mul hm).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
  have hu := (A.atTime z.1).u_pos z.2.1 z.2.2 y
  rw [norm_mul,Real.norm_of_nonneg hu.le]
  refine (mul_le_mul_of_nonneg_left (h _ ⟨Ioc_subset_Icc_self z.1.property,hy⟩) hu.le).trans ?_
  rw [mul_left_comm _ K]
  exact mul_le_mul_of_nonneg_left (he _ _ le_rfl _ _ hy) hK.le

include hL hf in
theorem regular_mean : Regular (A.mean f) := by
  obtain ⟨K,hK,h⟩ := hf.bound
  refine ⟨A.mean_measurable hf.measurable,?_,?_⟩
  · intro t x
    let F := A.atTime t
    apply continuous_iff_continuousAt.mpr
    intro θ
    let M := ‖θ‖+1
    obtain ⟨B,C,hB,hC,he⟩ := A.envelope hL M
    let k (v : ι → ℝ) := F.cap v / F.partition v x
    have hk : Continuous k := F.continuous_cap.div (F.continuous_partition x)
      (fun v => (F.partition_pos _ _).ne')
    have hn : ∀ᶠ v in 𝓝 θ, ‖v‖ < M ∧ k v < k θ+1 :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds (by unfold M; linarith))).and
        (hk.continuousAt.eventually (gt_mem_nhds (by linarith)))
    have hi := (((P.integrable.const_mul (k θ+1)).const_mul B).add
      (P.integrable.const_mul C)).const_mul K
    refine continuousAt_of_dominated (F := fun v y => F.u v x y * f (t,x,y))
      (.of_forall fun v => (A.mean_integrable hL hf (t,v,x)).aestronglyMeasurable) ?_ hi ?_
    · filter_upwards [hn] with v hv
      filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
      have hu := F.u_pos v x y
      have ht := Ioc_subset_Icc_self t.property
      have hg := (exp_pos _).le.trans (P.majorant _ ht _ hy)
      have hd : F.u v x y ≤ (k θ+1)*P.G y := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hv.2.le hg)
        unfold k u
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (F.exp_bound _ _ _ hy) (F.partition_pos _ _).le
      rw [norm_mul,Real.norm_of_nonneg hu.le]
      refine (mul_le_mul_of_nonneg_left (h _ ⟨ht,hy⟩) hu.le).trans ?_
      rw [mul_left_comm _ K]
      exact mul_le_mul_of_nonneg_left ((he _ _ hv.1.le _ _ hy).trans
        (add_le_add (mul_le_mul_of_nonneg_left hd hB.le) le_rfl)) hK.le
    exact ae_of_all _ fun y => ((F.u_continuous x y).mul continuous_const).continuousAt
  · intro M
    obtain ⟨B,C,_,_,he⟩ := A.envelope hL M
    refine ⟨|K * (B*1+C*∫ y in d.I, P.G y)| + 1,by positivity,?_⟩
    rintro ⟨t,θ,x⟩ hθ
    let F := A.atTime t
    have hm := F.mass θ x
    have hi := ((hm.1.const_mul B).add (P.integrable.const_mul C)).const_mul K
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      (A.mean_integrable hL hf (t,θ,x)).norm hi ?_).trans ?_)
    · filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
      have hu := F.u_pos θ x y
      rw [norm_mul,Real.norm_of_nonneg hu.le]
      refine (mul_le_mul_of_nonneg_left (h _ ⟨Ioc_subset_Icc_self t.property,hy⟩) hu.le).trans ?_
      rw [mul_left_comm _ K]
      exact mul_le_mul_of_nonneg_left (he t θ hθ x y hy) hK.le
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hm.1.const_mul B) (P.integrable.const_mul C),
      integral_const_mul,integral_const_mul,hm.2]
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)

end Stage
end
end LSV.Calibration.V5
