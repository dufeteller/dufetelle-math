/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeakSquare

/-!
# Testing a bounded sequence of slopes by arbitrary L² functions
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}


variable {G F : ℕ → ℝ → ℝ}

theorem subsequence {u : ℕ → ℝ} {x : ℝ}
    (h : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      Tendsto (u ∘ σ) (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 x)) :
    Tendsto u atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  by_contra hn
  have hh : ∀ᶠ n in atTop, dist (u n) x < ε := by
    have hu : ∀ n : ℕ, ∃ m ≥ n, ε ≤ dist (u m) x := by simpa using hn
    choose σ hσ hh using hu
    have hs : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
    have ht := (h σ hs).eventually (Metric.ball_mem_nhds x he)
    obtain ⟨n,h'⟩ := ht.exists
    exact (not_lt_of_ge (hh n) h').elim
  exact hn hh

theorem primitive_pair (hc : a ≤ c) (hb : c ≤ b) (_hi : IntegrableOn g (Icc a b)) :
    (∫ x in Icc a b, g x * (Icc a c).indicator (fun _ => (1:ℝ)) x) =
      ∫ x in a..c, g x := by
  simp_rw [← indicator_mul_right,mul_one]
  rw [integral_indicator measurableSet_Icc,
    Measure.restrict_restrict_of_subset (Icc_subset_Icc le_rfl hb),
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hc]

theorem identify (hab : a < b) (hp : IntegrableOn h (Icc a b))
    (hf : ∀ x ∈ Icc a b, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hg : ∀ n, IntegrableOn (G n) (Icc a b))
    (hd : ∀ n, ∀ x ∈ Icc a b, HasDerivAt (F n) (G n x) x)
    (hu : ∀ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Icc a b)) →
      Tendsto (fun n => ∫ x in Icc a b, G n x * g x) (Ultrafilter.of atTop : Ultrafilter ℕ)
        (𝓝 (∫ x in Icc a b, h x*g x))) :
    h =ᵐ[volume.restrict (Icc a b)] deriv f := by
  have he (c : ℝ) (hc : c ∈ Icc a b) : f c = (∫ x in a..c, h x) + f a := by
    have hh := hu _ ((memLp_const (1:ℝ)).indicator (measurableSet_Icc (a := a) (b := c)))
    rw [primitive_pair hc.1 hc.2 hp] at hh
    have hr := ((hf c hc).sub (hf a (left_mem_Icc.mpr hab.le))).mono_left
      (Ultrafilter.of_le atTop)
    apply (sub_eq_iff_eq_add).mp
    apply tendsto_nhds_unique _ hh
    refine hr.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [primitive_pair hc.1 hc.2 (hg n)]
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hc.1).mpr
      ((hg n).mono_set (Icc_subset_Icc le_rfl hc.2))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx =>
      hd n x (Icc_subset_Icc le_rfl hc.2 (by rwa [uIcc_of_le hc.1] at hx))) hi).symm
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hp
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hi.ae_hasDerivAt_integral]
    with x hx hh
  have hx' : x ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx
  exact (((hh hx' _ left_mem_uIcc).add_const (f a)).congr_of_eventuallyEq
    (Eventually.mono (Icc_mem_nhds hx.1 hx.2) fun _ hz => he _ hz)).deriv.symm

theorem weak_slopes (hab : a < b) (hk : 0 < K)
    (hf : ∀ x ∈ Icc a b, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hg : ∀ n, MemLp (G n) 2 (volume.restrict (Icc a b)) ∧ (∫ x in Icc a b, G n x^2) ≤ K)
    (hd : ∀ n, ∀ x ∈ Icc a b, HasDerivAt (F n) (G n x) x)
    (hh : MemLp h 2 (volume.restrict (Icc a b))) :
    Tendsto (fun n => ∫ x in Icc a b, G n x*h x) atTop (𝓝 (∫ x in Icc a b, deriv f x*h x)) := by
  apply subsequence
  intro σ hσ
  obtain ⟨H,_,hH,_,hu⟩ := square_limit (g := G ∘ σ) hk (fun n => hg (σ n))
  have he := identify (F := F ∘ σ) hab (hH.integrable (by norm_num))
    (fun x hx => (hf x hx).comp hσ) (fun n => (hg (σ n)).1.integrable (by norm_num))
    (fun n => hd (σ n)) hu
  have heq : (∫ x in Icc a b, H x*h x) = ∫ x in Icc a b, deriv f x*h x :=
    integral_congr_ae (he.mul (EventuallyEq.refl _ h))
  rw [← heq]
  exact hu h hh

end Chain

end
end LSV.Calibration.CIR
