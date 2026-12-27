/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Horizon

/-!
# An undiscounted terminal estimate with a signed integrable source
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ)


variable (u : ℝ → ι → ℝ)

theorem signed_horizon (hQ : V5.PriceEquation J.D.a J.D.T J.Z.Q) (hu : Continuous u)
    (hs : J.Solves u J.D.T) (h₀ : u 0 = J.A.initial μ) (hμ : J.A.U.Initial μ)
    {g : ℝ → ℝ} (hj : IntegrableOn g (Ioc 0 J.D.T))
    (h : ∀ᵐ s ∂volume.restrict (Ioc 0 J.D.T), ∀ ht : s ∈ Ioc 0 J.D.T,
      J.flux u ⟨s,ht⟩ ≤ g s) :
    0 ≤ (∫ z, J.A.U.U z.2 ∂(μ : Measure (ℝ × ℝ))) + 1 + J.D.offset J.A.P J.m +
      ∫ s in Ioc 0 J.D.T, g s := by
  obtain ⟨η,hη,he⟩ := J.entry hu h₀ hμ zero_lt_one
  let a (n : ℕ) := min J.D.T η / (n+1:ℝ)
  have hp (n : ℕ) : 0 < a n := div_pos (lt_min J.D.pos hη) (by positivity)
  have ha (n : ℕ) : a n ≤ min J.D.T η :=
    div_le_self (lt_min J.D.pos hη).le (by simp)
  have ht (n : ℕ) := (ha n).trans (min_le_left _ _)
  have hlim : Tendsto a atTop (nhds 0) := by
    simpa only [a,mul_zero,mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (min J.D.T η)
  have hconv : Tendsto (fun n => ∫ s in Ioc (a n) J.D.T, g s) atTop
      (nhds (∫ s in Ioc 0 J.D.T, g s)) := by
    have hh := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 J.D.T))
      (F := fun n => (Ioc (a n) J.D.T).indicator g) (f := g) (fun s => ‖g s‖)
      (fun n => (hj.indicator measurableSet_Ioc).aestronglyMeasurable) hj.norm
      (fun n => ae_of_all _ fun s => norm_indicator_le_norm_self _ _) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h'
        apply tendsto_const_nhds.congr'
        filter_upwards [hlim.eventually (gt_mem_nhds h'.1)] with n hn
        exact (indicator_of_mem (show s ∈ Ioc (a n) J.D.T from ⟨hn,h'.2⟩) g).symm)
    apply hh.congr' (Eventually.of_forall fun n => ?_)
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset
      (Ioc_subset_Ioc_left (hp n).le)]
  refine ge_of_tendsto (hconv.const_add _) (Eventually.of_forall fun n => ?_)
  let t : J.D.Time := ⟨a n,hp n,ht n⟩
  have sub : Ioc (a n) J.D.T ⊆ Ioc 0 J.D.T := Ioc_subset_Ioc_left (hp n).le
  obtain ⟨hi,hb⟩ := J.balance u hQ hu hs t J.D.terminal (ht n)
  have hl : J.energy u J.D.terminal - J.energy u t ≤ ∫ s in Ioc (a n) J.D.T, g s := by
    rw [hb]
    refine integral_mono_ae (hi.mono_set Ioc_subset_Icc_self) (hj.mono_set sub) ?_
    filter_upwards [ae_mono (Measure.restrict_mono_set _ sub) h,
      ae_restrict_mem measurableSet_Ioc] with s h' hs'
    rw [extend,dite_eq_left (sub hs')]
    exact h' _
  have hn := J.level_nonneg u J.D.terminal
  rw [level,extend,dite_eq_left J.D.terminal.property] at hn
  linarith only [hn,hl,he t ((ha n).trans (min_le_right _ _))]

end Scheme

end
end LSV.Calibration.CIR
