/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LawMollifier
import LSV.Interval.ZeroDensity

/-!
# Strong convergence at a fixed smoothing scale

A limit law is needed only at each time separately. The measurable
limit of the space-time convolutions is obtained directly by liminf.
The mass bound is one even in the initial interval in which the
approximating density is zero.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff Convolution
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → InteriorTest d} {L : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

theorem slice_convergence (d : Model) (f : ℕ → Point → ℝ)
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) d.ambient)
    (hp : ∀ n z, 0 ≤ f n z)
    (hb : ∀ n t, (∫ z, f n (t,z)) ≤ 1)
    (h : ∀ t ∈ Ioc 0 d.T, ∃ g : ℝ × ℝ → ℝ, Integrable g volume ∧
      (∫ z, g z) = 1 ∧ (∀ z, Tendsto (fun n => f n (t,z)) atTop (𝓝 (g z))) ∧
      Tendsto (fun n => ∫ z, f n (t,z)) atTop (𝓝 1)) :
    ∃ g : Point → ℝ, Integrable g d.ambient ∧
      Tendsto (fun n => ∫ z, |f n z - g z| ∂d.ambient) atTop (𝓝 0) := by
  let G := fun z => liminf (fun n => f n z) atTop
  have hm' : Measurable G := Measurable.liminf hm
  have he (t : ℝ) (ht : t ∈ Ioc 0 d.T) :
      Integrable (fun z => G (t,z)) volume ∧ (∫ z, G (t,z)) = 1 ∧
      (∀ z, Tendsto (fun n => f n (t,z)) atTop (𝓝 (G (t,z)))) ∧
      (∀ z, 0 ≤ G (t,z)) := by
    obtain ⟨g,hg,hg',hg'',_⟩ := h t ht
    have hu : (fun z => G (t,z)) = g := funext fun z => (hg'' z).liminf_eq
    simp only [show ∀ z, G (t,z) = g z from congrFun hu]
    exact ⟨hg,hg',hg'',fun z => ge_of_tendsto (hg'' z) (Eventually.of_forall fun n => hp _ _)⟩
  have hi' : Integrable G d.ambient := by
    refine (integrable_prod_iff hm'.aestronglyMeasurable).mpr
      ⟨d.ae_clock.mono fun t ht => (he t ht).1,?_⟩
    refine (integrable_const (1:ℝ)).congr ?_
    filter_upwards [d.ae_clock] with t ht
    simp only [Real.norm_of_nonneg ((he t ht).2.2.2 _),(he t ht).2.1]
  have ha : ∀ᵐ z ∂d.ambient, z.1 ∈ Ioc 0 d.T :=
    Measure.quasiMeasurePreserving_fst.ae d.ae_clock
  refine ⟨G,hi',nonnegative_L1_of_mass_convergence f G hi hi' (fun n => ae_of_all _ (hp n))
    (ha.mono fun z hz => (he _ hz).2.2.2 _) (ha.mono fun z hz => (he _ hz).2.2.1 _) ?_⟩
  simp_rw [integral_prod _ (hi _),integral_prod _ hi']
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun n => (hi n).integral_prod_left.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun t => (Real.norm_of_nonneg
      (integral_nonneg (fun z => hp n (t,z)))).trans_le (hb n t)
  · filter_upwards [d.ae_clock] with t ht
    rw [(he t ht).2.1]
    obtain ⟨_,_,_,_,hh⟩ := h t ht
    exact hh

namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)

def smoothed (k n : ℕ) := spatialMollification k (d.extended (S.density q n))

theorem smoothed_law (k n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) (z : ℝ × ℝ) :
    S.smoothed q k n (t,z) = smoothLaw k (S.law q n t) z := by
  change lsvMollify k (fun y => d.extended (S.density q n) (t,y)) z = _
  rw [lsvMollify_eq_right,convolution_def,smoothLaw,S.law_eq q n ht,Model.sliceLaw,
    integral_withDensity_ofReal _ _ (Model.slice_measurable (S.measurable q n) t).aemeasurable
      (ae_of_all _ fun _ => S.nonnegative q _ _)]
  exact d.extended_average (S.density q n) t (fun y => lsvKernel k (z-y))

theorem smoothed_bound (k n : ℕ) (t : ℝ) : (∫ z, S.smoothed q k n (t,z)) ≤ 1 := by
  by_cases ht : t ∈ Icc (S.W n).τ d.T
  · simp_rw [S.smoothed_law q k n ht]
    exact (smoothLaw_mass k _).2.le
  have he (z : ℝ × ℝ) : d.extended (S.density q n) (t,z) = 0 := by
    by_cases hz : z ∈ d.band <;>
      simp [Model.extended,hz,Model.slice,density,Window.joint,ht]
  simp [smoothed,spatialMollification,lsvMollify_eq_right,convolution_def,he]

theorem smoothed_limit {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (h : ∀ t ∈ Ioc 0 d.T, ∃ ν : ProbabilityMeasure (ℝ × ℝ), d.Lives ν ∧
      Tendsto (fun n => S.law q (σ n) t) atTop (𝓝 ν)) (k : ℕ) :
    ∃ g : Point → ℝ, Integrable g d.ambient ∧
      Tendsto (fun n => ∫ z, |S.smoothed q k (σ n) z - g z| ∂d.ambient) atTop (𝓝 0) := by
  have hm (n : ℕ) := d.extended_measurable (S.measurable q (σ n))
  have hi (n : ℕ) := d.extended_integrable (S.integrable_density q (σ n))
  refine slice_convergence d (fun n => S.smoothed q k (σ n))
    (fun n => spatialMollification_measurable k _ (hm n))
    (fun n => spatialMollification_integrable d.clock k _ (hm n) (hi n))
    (fun n z => lsvMollify_nonneg k _ (ae_of_all _ fun _ =>
      d.extended_nonnegative (S.nonnegative q (σ n)) _) z.2)
    (fun n => S.smoothed_bound q k (σ n)) ?_
  intro t ht
  obtain ⟨ν,_,hν⟩ := h t ht
  have he := hσ.tendsto_atTop.eventually (S.starts.eventually (gt_mem_nhds ht.1))
  refine ⟨smoothLaw k ν,(smoothLaw_mass k ν).1,(smoothLaw_mass k ν).2,fun z => ?_,?_⟩
  · apply (smoothLaw_tendsto k hν z).congr'
    filter_upwards [he] with n hn
    exact (S.smoothed_law q k (σ n) ⟨hn.le,ht.2⟩ z).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    simp_rw [S.smoothed_law q k (σ n) (t := t) ⟨hn.le,ht.2⟩]
    exact (smoothLaw_mass k _).2.symm

end Approximation
end
end LSV.Interval
