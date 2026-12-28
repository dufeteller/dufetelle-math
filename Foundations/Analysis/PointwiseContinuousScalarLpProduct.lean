/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedContinuousScalarLpProduct
import Foundations.Analysis.BochnerSquareDominatedConvergence
import Foundations.Analysis.TimeContinuousImageGraph

/-! Strong continuity of uniformly bounded, pointwise continuous multipliers. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace DufetelleMath.Analysis

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}

local notation "A" => BoundedContinuousFunction X ℝ
local notation "E" => (Lp ℝ 2 μ : Type _)

/-- Strong continuity uses continuity at each price point and a common
uniform coefficient bound. -/
theorem continuous_pointwiseScalarLpProduct {S : Type*} [TopologicalSpace S] [FirstCountableTopology S]
    (a : S → A) {K : ℝ} (hB : ∀ t, ‖a t‖ ≤ K)
    (ha : ∀ x, Continuous (fun t => a t x)) :
    Continuous (fun w : S × E => boundedContinuousScalarLpProduct (a w.1) w.2) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  let M := boundedContinuousScalarLpProduct (μ := μ)
  let q (z : S × E) := M (a z.1) w.2
  have hq : Tendsto q (𝓝 w) (𝓝 (q w)) := by
    let bound (x : X) := (2*K)^2*‖w.2 x‖^2
    have hi : Integrable bound μ := by
      have H := (Lp.memLp w.2).norm
      have hSq : Integrable (fun x => ‖w.2 x‖^2) μ :=
        (H.integrable_mul H).congr (ae_of_all _ fun x => (pow_two ‖w.2 x‖).symm)
      exact hSq.const_mul _
    refine tendsto_Lp_two_of_dominated_convergence q (q w) (fun z x => a z.1 x*w.2 x)
      bound (fun z => (boundedContinuousScalarLpProduct_ae (a z.1) w.2).symm) hi ?_ ?_
    · apply Eventually.of_forall
      intro z
      filter_upwards [boundedContinuousScalarLpProduct_ae (a w.1) w.2] with x hx
      change ‖a z.1 x*w.2 x-M (a w.1) w.2 x‖^2 ≤ bound x
      rw [hx,← sub_mul,norm_mul]
      have hD : ‖a z.1 x-a w.1 x‖ ≤ 2*K := (norm_sub_le _ _).trans
        ((add_le_add ((a z.1).norm_coe_le_norm x |>.trans (hB z.1))
          ((a w.1).norm_coe_le_norm x |>.trans (hB w.1))).trans_eq (two_mul K).symm)
      exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) 2).trans_eq
        (by simp only [bound,mul_pow])
    · filter_upwards [boundedContinuousScalarLpProduct_ae (a w.1) w.2] with x hx
      change M (a w.1) w.2 x = a w.1 x*w.2 x at hx
      rw [hx]
      exact ((ha x).continuousAt.tendsto.comp continuous_fst.continuousAt.tendsto).mul_const _
  have hRem : Tendsto (fun z : S × E => M (a z.1) (z.2-w.2)) (𝓝 w) (𝓝 0) := by
    have hControl : Tendsto (fun z : S × E => K*‖z.2-w.2‖) (𝓝 w) (𝓝 0) := by
      have hs : Tendsto (fun z : S × E => z.2) (𝓝 w) (𝓝 w.2) := continuous_snd.continuousAt
      simpa only [sub_self,norm_zero,mul_zero] using
        ((hs.sub (tendsto_const_nhds (x := w.2))).norm.const_mul K)
    apply squeeze_zero_norm' _ hControl
    exact Eventually.of_forall fun z => (norm_boundedContinuousScalarLpProduct_le (a z.1) (z.2-w.2)).trans
      (mul_le_mul_of_nonneg_right (hB z.1) (norm_nonneg _))
  have hSum := hRem.add hq
  have he (z : S × E) : M (a z.1) (z.2-w.2)+q z = M (a z.1) z.2 := by
    change M (a z.1) (z.2-w.2)+M (a z.1) w.2 = _
    rw [map_sub,sub_add_cancel]
  show Tendsto (fun z : S × E => M (a z.1) z.2) (𝓝 w) (𝓝 (M (a w.1) w.2))
  simpa only [he,zero_add,q] using hSum

variable {T : ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)

/-- The same coefficient multiplies arbitrary square-integrable Bochner
paths, using only pointwise time continuity of its spatial values. -/
theorem exists_pointwiseScalarBochnerProduct (hT : 0 ≤ T) (a : Θ → A) {K : ℝ}
    (hB : ∀ t, ‖a t‖ ≤ K) (ha : ∀ x, Continuous (fun t => a t x)) (u : Lp E 2 τ) :
    ∃ v : Lp E 2 τ, ‖v‖ ≤ K*‖u‖ ∧
      v =ᵐ[τ] fun t => boundedContinuousScalarLpProduct (a (clampTimeInterval hT t)) (u t) := by
  let prod : Θ × E → E := fun z => boundedContinuousScalarLpProduct (a z.1) z.2
  let path : ℝ → Θ × E := fun t => (clampTimeInterval hT t,u t)
  let f : ℝ → E := prod ∘ path
  have hProd : Continuous prod := continuous_pointwiseScalarLpProduct (μ := μ) a hB ha
  have hTime : AEStronglyMeasurable (clampTimeInterval hT) τ := (clampTimeInterval hT).continuous.aestronglyMeasurable
  have hPath : AEStronglyMeasurable path τ := hTime.prodMk (Lp.aestronglyMeasurable u)
  have hm : AEStronglyMeasurable f τ := hProd.comp_aestronglyMeasurable hPath
  have hf : ∀ t, ‖f t‖ ≤ K*‖u t‖ := fun t =>
    (norm_boundedContinuousScalarLpProduct_le _ _).trans
      (mul_le_mul_of_nonneg_right (hB (clampTimeInterval hT t)) (norm_nonneg _))
  have hL : MemLp f 2 τ := (Lp.memLp u).of_le_mul hm (ae_of_all _ hf)
  refine ⟨hL.toLp f,?_,hL.coeFn_toLp⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  exact (hL.coeFn_toLp).mono fun t ht => (congrArg norm ht).le.trans (hf t)

end DufetelleMath.Analysis
