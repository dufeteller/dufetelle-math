/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Potential
import LSV.Calibration.CIR.ContinuousPartition
import LSV.Calibration.V5.Generator

/-!
# Conditional reconstruction for ambient tests, including nonzero boundary traces
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)

abbrev Inputs (ι : Type) := Ioi (0:ℝ) × (ι → ℝ) × ℝ

structure Stage (ι : Type) where
  P : Parameters
  U : Potential
  test : ι → smoothCompactTests

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

def z (v : ι → ℝ) (x y : ℝ) := ∑ i, v i * A.test i (x,y)
def cap (v : ι → ℝ) := ∑ i, |v i| * ‖boundedTest (A.test i)‖

theorem cap_continuous : Continuous A.cap := by unfold cap; fun_prop

theorem bound (v : ι → ℝ) (x y : ℝ) : |A.z v x y| ≤ A.cap v := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((boundedTest (A.test i)).norm_coe_le_norm _) (abs_nonneg _)

theorem lipschitz (v : ι → ℝ) (x : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y > 0, A.z v x 0 - A.z v x y ≤ B*y := by
  choose L hL using fun i => ContDiff.lipschitzWith_of_hasCompactSupport
    (A.test i).property.2 (A.test i).property.1 (by simp)
  refine ⟨∑ i, |v i| * (L i : ℝ),by positivity,fun y hy => ?_⟩
  rw [z,z,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (hL i).dist_le_mul (x,0) (x,y)
  simp only [Prod.dist_eq,dist_self,dist_zero_left,Real.norm_eq_abs,abs_of_pos hy,
    max_eq_right hy.le,Real.dist_eq] at h
  rw [← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem continuous_z : Continuous (fun w : Inputs ι × ℝ => A.z w.1.2.1 w.1.2.2 w.2) := by
  have hc (i : ι) := (A.test i).property.1.continuous
  unfold z
  fun_prop

def slice (w : Inputs ι) : Slice where
  mode := A.U.mode
  ν := A.P.ν
  τ := w.1.val
  shape := A.P.positive
  thermal := w.1.2
  F y := A.z w.2.1 w.2.2 y - A.U.U y
  measurable := (A.continuous_z.measurable.comp
    (measurable_const.prodMk measurable_id)).sub A.U.measurable
  continuous := (A.continuous_z.comp (continuous_const.prodMk continuous_id)).continuousOn.sub
    A.U.continuous
  tail := ⟨A.cap w.2.1,fun y hy => by
    linarith [(abs_le.mp (A.bound w.2.1 w.2.2 y)).2,A.U.growth y hy.le]⟩
  lower := by
    intro h
    obtain ⟨α,K,hα,hK,hl⟩ := A.U.edge h
    obtain ⟨B,hB,hb⟩ := A.lipschitz w.2.1 w.2.2
    exact ⟨α,K+B,hα,add_nonneg hK hB,fun y hy => by linarith [hl y hy,hb y hy.1]⟩

theorem variation (w : Inputs ι) : Variation A.slice w where
  mode := fun _ => rfl
  shape := fun _ => rfl
  thermal := (continuous_subtype_val.comp continuous_fst).continuousAt
  sections y _ := ((A.continuous_z.comp (continuous_id.prodMk continuous_const)).sub
    (continuous_const (y := A.U.U y))).continuousAt
  tail := by
    have hc : Continuous (fun w : Inputs ι => A.cap w.2.1) :=
      A.cap_continuous.comp continuous_snd.fst
    refine ⟨A.cap w.2.1+1,?_⟩
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (lt_add_one (A.cap w.2.1)))]
      with z hz y hy
    change A.z z.2.1 z.2.2 y - A.U.U y ≤ _
    linarith [(abs_le.mp (A.bound z.2.1 z.2.2 y)).2,A.U.growth y hy.le]
  edge := by
    intro _ ψ hψ
    let l := (𝓝 w) ×ˢ (𝓝[≥] (0:ℝ))
    have ht : Tendsto (fun z : Inputs ι × ℝ => (A.slice z.1).F z.2) l
        (𝓝 ((A.slice w).F 0)) := by
      have hh := (A.continuous_z.tendsto (w,0)).mono_left
        (show l ≤ 𝓝 (w,0) by rw [nhds_prod_eq]; exact prod_mono le_rfl nhdsWithin_le_nhds)
      exact hh.sub ((A.U.continuous 0 self_mem_Ici).tendsto.comp tendsto_snd)
    obtain ⟨s,hs,t,ht',h⟩ := mem_prod_iff.mp (ht (gt_mem_nhds hψ))
    obtain ⟨r,hr,he⟩ := Metric.mem_nhdsWithin_iff.mp ht'
    refine ⟨r,hr,?_⟩
    filter_upwards [hs] with z hz y hy
    exact h (show (z,y) ∈ s ×ˢ t from ⟨hz,he ⟨by
      simpa [Metric.mem_ball,abs_of_nonneg hy.1] using hy.2,hy.1⟩⟩)

theorem continuous_psi : Continuous (fun z => (A.slice z).psi) :=
  continuous_iff_continuousAt.mpr fun w => (A.variation w).psi

theorem continuous_L : Continuous (fun z => (A.slice z).L) :=
  continuous_iff_continuousAt.mpr fun w => (A.variation w).scale

end Stage

end
end LSV.Calibration.CIR
