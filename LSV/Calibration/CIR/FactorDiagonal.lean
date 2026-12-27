/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorProbe

/-!
# Varying a bounded scalar observable along a continuous path
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Diagonal
variable {x t T B : ℝ} {a b : ℝ → ℝ → ℝ}


def step (a : ℝ → ℝ → ℝ) (x t : ℝ) := (a t t - a x t) / (t-x)

theorem intermediate (hx : x ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T) (hne : t ≠ x)
    (h : ∀ u ∈ Ioo 0 T, HasDerivAt (fun v => a v t) (b u t) u) :
    ∃ u ∈ Ioo 0 T, dist u x ≤ dist t x ∧ b u t = step a x t := by
  have hc : ContinuousOn (fun v => a v t) (Ioo 0 T) := fun v hv =>
    (h v hv).continuousAt.continuousWithinAt
  rcases hne.lt_or_gt with hl|hl
  · have hs : Icc t x ⊆ Ioo 0 T := Icc_subset_Ioo ht.1 hx.2
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun v => a v t) (fun v => b v t) hl
      (hc.mono hs) (fun v hv => h v (hs (Ioo_subset_Icc_self hv)))
    refine ⟨u,hs (Ioo_subset_Icc_self hu),?_,he.trans ?_⟩
    · rw [Real.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr hu.2),abs_of_neg (sub_neg.mpr hl)]
      linarith [hu.1]
    unfold step
    exact (by rw [← neg_sub (a t t),← neg_sub t x,neg_div_neg_eq])
  have hs : Icc x t ⊆ Ioo 0 T := Icc_subset_Ioo hx.1 ht.2
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun v => a v t) (fun v => b v t) hl
    (hc.mono hs) (fun v hv => h v (hs (Ioo_subset_Icc_self hv)))
  refine ⟨u,hs (Ioo_subset_Icc_self hu),?_,he⟩
  rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hu.1),abs_of_pos (sub_pos.mpr hl)]
  linarith [hu.2]

theorem step_limit (hx : x ∈ Ioo 0 T)
    (h : ∀ t ∈ Ioo 0 T, ∀ u ∈ Ioo 0 T, HasDerivAt (fun v => a v t) (b u t) u)
    (hc : ContinuousAt (Function.uncurry b) (x,x)) :
    Tendsto (step a x) (𝓝[≠] x) (𝓝 (b x x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp hc ε he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hd)] with t hn ht hd'
  obtain ⟨u,_,hu,hh⟩ := intermediate hx ht hn (h _ ht)
  rw [← hh]
  exact hδ (x := (u,t)) (by rw [Prod.dist_eq];exact max_lt (hu.trans_lt hd') hd')

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {f g : ℝ → ℝ → Ω → ℝ}

theorem diagonal (hx : x ∈ Ioo 0 T)
    (hi : ∀ u ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T, Integrable (f u t) ν)
    (h : ∀ᵐ z ∂ν, ∀ t ∈ Ioo 0 T, ∀ u ∈ Ioo 0 T,
      HasDerivAt (fun v => f v t z) (g u t z) u ∧ ‖g u t z‖ ≤ B)
    (hc : ∀ᵐ z ∂ν, ContinuousAt (fun w : ℝ × ℝ => g w.1 w.2 z) (x,x))
    (hf : HasDerivAt (fun t => ∫ z, f x t z ∂ν) (-(∫ z, g x x z ∂ν)) x) :
    HasDerivAt (fun t => ∫ z, f t t z ∂ν) 0 x := by
  let R (t : ℝ) (z : Ω) := step (fun u v => f u v z) x t
  have hn : ∀ᶠ t in 𝓝[≠] x, t ∈ Ioo 0 T ∧ t ≠ x :=
    by filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx),self_mem_nhdsWithin]
       exact fun _ ht h' => ⟨ht,h'⟩
  have hs : Tendsto (fun t => ∫ z, R t z ∂ν) (𝓝[≠] x) (𝓝 (∫ z, g x x z ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hn] with t ht
      exact (((hi t ht.1 t ht.1).sub (hi x hx t ht.1)).div_const (t-x)).aestronglyMeasurable
    · filter_upwards [hn] with t ht
      filter_upwards [h] with z hz
      obtain ⟨u,hu,_,he⟩ := intermediate (a := fun u v => f u v z) (b := fun u v => g u v z)
        hx ht.1 ht.2 (fun u hu => (hz t ht.1 u hu).1)
      unfold R
      rw [← he]
      exact (hz t ht.1 u hu).2
    filter_upwards [h,hc] with z hz hc'
    exact step_limit (a := fun u v => f u v z) (b := fun u v => g u v z)
      hx (fun t ht u hu => (hz t ht u hu).1) hc'
  have hu := hs.add (hasDerivAt_iff_tendsto_slope.mp hf)
  rw [add_neg_cancel] at hu
  refine hasDerivAt_iff_tendsto_slope.mpr (hu.congr' ?_)
  filter_upwards [hn] with t ht
  simp only [R,step,slope_def_field]
  rw [integral_div,integral_sub (hi t ht.1 t ht.1) (hi x hx t ht.1)]
  ring

end Diagonal
end
end LSV.Calibration.CIR
