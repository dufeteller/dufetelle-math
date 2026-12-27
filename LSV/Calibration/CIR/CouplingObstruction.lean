/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingCompetitor

/-!
# A strictly positive approximation cost for every absolutely continuous price coefficient
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open Layer (gamma shrink gamma_pos)
open Wave (base base_pos cut cut_range)
namespace Coupling
variable {ν δ a b d s r t x y p B K : ℝ}

variable (hν : ν ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)

variable (hd : small d) (hu : t ∈ dates d)

variable {g : Field}


include hν

theorem choose_scale :
    ∃ r, small r ∧ 8*drift ν*r^2 ≤ contrast ν ∧ 256*r^3 ≤ 2*signal ν^2 := by
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have he : Tendsto (fun r : ℝ => 8*drift ν*r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hi.pow 2).const_mul (8*drift ν)
  have hh : Tendsto (fun r : ℝ => 256*r^3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hi.pow 3).const_mul 256
  have hs := signal_pos hν
  apply Eventually.exists (f := 𝓝[>] (0:ℝ))
  filter_upwards [self_mem_nhdsWithin,hi.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32)),
    he.eventually (gt_mem_nhds (contrast_pos hν)),hh.eventually
      (gt_mem_nhds (by positivity : 0 < 2*signal ν^2))] with r hr h₁ h₂ h₃
  exact ⟨⟨hr,h₁⟩,le_of_lt h₂,le_of_lt h₃⟩

theorem uniform_cost : ∃ c > (0:ℝ), ∀ g, Competitor ν g → c ≤ loss ν g*(1+effort g) := by
  obtain ⟨r,hr,hs,hh⟩ := choose_scale hν
  obtain ⟨b,hb,hB⟩ := floor
  let L := b*(ν/2)
  have hL : 0 < L := mul_pos hb (half_pos hν.1)
  have hp := hr.1
  have hS := signal_pos hν
  refine ⟨2*signal ν^2*r^3*L,by positivity,fun g hg => ?_⟩
  have hv := effort_nonneg g
  let V := 1+effort g
  have hV : 0 < V := by unfold V; positivity
  have he : r^3 ∈ Icc ((0:ℝ)^3*V) (r^3*V) :=
    ⟨by simp; positivity,le_mul_of_one_le_right (by positivity) (by unfold V; linarith)⟩
  obtain ⟨d,hd,hd'⟩ := intermediate_value_Icc hp.le
    (show ContinuousOn (fun z : ℝ => z^3*V) (Icc 0 r) by fun_prop) he
  change d^3*V = r^3 at hd'
  have hd₀ : small d := by
    refine ⟨lt_of_le_of_ne hd.1 ?_,hd.2.trans_lt hr.2⟩
    rintro rfl
    simp at hd'
    exact (pow_pos hp 3).ne hd'
  have hd₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.1 hd.2 2)
    (show 0 ≤ 8*drift ν by have := drift_pos hν; positivity)
  have hu := tradeoff hν hd₀ (hd₁.trans hs) hg hb hB
  have hk : 256*d^3*effort g ≤ 2*signal ν^2 := by
    apply le_trans _ hh
    rw [← hd',← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by unfold V; linarith)
      (by have := hd.1; positivity)
  have hr' : 2*signal ν^2*d^3 ≤ loss ν g/L := by
    unfold L
    linarith only [hu,mul_le_mul_of_nonneg_right hk (pow_nonneg hd.1 3)]
  have hw := mul_le_mul_of_nonneg_right ((le_div_iff₀ hL).mp hr') hV.le
  change _ ≤ loss ν g*V
  rw [← hd']
  exact le_trans (le_of_eq (by ring)) hw

theorem no_approximation : ¬ Approximable ν := by
  rintro ⟨G,hG,h⟩
  obtain ⟨c,hc,he⟩ := uniform_cost hν
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hc)).exists
  exact (not_le_of_gt hn) (he _ (hG n))

end Coupling

end
end LSV.Calibration.CIR
