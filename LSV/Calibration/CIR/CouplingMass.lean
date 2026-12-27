/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingError

/-!
# Failure of both sufficient mass criteria including the endpoint index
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


def rate (ν : ℝ) := 8*(1+bonus ν)
def scale (ν r : ℝ) := √(r/rate ν)

def Compensation (ν : ℝ) : Prop :=
  ∃ (C : ℝ) (s : ℕ → ℝ), Tendsto s atTop (𝓝[>] 0) ∧
    ∀ᶠ n in atTop, massCost ν (s n) ≤ C*(s n)^2

def MassBound (ν : ℝ) : Prop :=
  ∃ C l : ℝ, 0 < l ∧ ∀ᵐ z ∂area, ∀ s ∈ Ioo (0:ℝ) 1, low ν s z ≤ C*s^l

theorem scale_limit (ν : ℝ) :
    Tendsto (scale ν) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  unfold scale; simpa using (hi.div_const (rate ν)).sqrt

include hν

theorem rate_pos : 0 < rate ν := by have := bonus_pos hν.1; unfold rate; positivity

theorem scale_eq (hr : 0 < r) : rate ν * scale ν r^2 = r := by
  have := rate_pos hν
  rw [scale,sq_sqrt (by positivity),mul_div_cancel₀ _ this.ne']

theorem error_eventually :
    ∀ᶠ r in 𝓝[>] (0:ℝ), small (scale ν r) ∧ ∀ z ∈ rect (scale ν r), 1/512 ≤ error ν r z := by
  filter_upwards [self_mem_nhdsWithin,(scale_limit ν).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32)),(retained_limit hν).eventually
    (gt_mem_nhds (by norm_num : (1:ℝ) < 1+1/512))] with r hr hs hg
  have hp : 0 < r := hr
  have hd : small (scale ν r) := ⟨sqrt_pos.mpr (div_pos hp (rate_pos hν)),hs⟩
  refine ⟨hd,?_⟩
  rintro ⟨t,x⟩ ⟨ht',hx⟩
  obtain ⟨ha,hb⟩ := active_dates hd ht'
  refine error_core hν ha (rect_core hd ht' hx) hp ?_ (le_of_lt hg)
  have he := pow_le_pow_left₀ (span_fine t).1.le hb.2 2
  have hu := scale_eq hν hp
  unfold rate at hu
  rw [width]
  nlinarith only [hu,mul_le_mul_of_nonneg_left he
    (show 0 ≤ 1+bonus ν by linarith [bonus_pos hν.1])]

theorem no_compensation : ¬ Compensation ν := by
  rintro ⟨C,s,hs,hC⟩
  obtain ⟨b,hb,hB⟩ := floor
  have hh : Tendsto (fun r => C*rate ν^2*scale ν r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (scale_limit ν).const_mul (C*rate ν^2)
  obtain ⟨n,hn,hr,⟨hd,he⟩,hl⟩ := (hC.and (hs.eventually
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and ((error_eventually hν).and
      (hh.eventually (gt_mem_nhds (by positivity : 0 < 2*(b*(1/512)^2)))))))).exists
  have hu := (lower_cost hν hd hb hB he).trans hn
  have hp : 0 < s n := hr
  have hk := mul_lt_mul_of_pos_right (show C*rate ν^2*scale ν (s n) < 2*(b*(1/512)^2)
    from hl) (pow_pos hd.1 3)
  have hv : C * s n ^ 2 = C*rate ν^2 * scale ν (s n) * scale ν (s n)^3 := by
    conv => lhs; rw [← scale_eq hν hp]
    ring
  linarith only [hk,hu,hv]

theorem no_mass_bound : ¬ MassBound ν := by
  rintro ⟨C,l,hl,hC⟩
  have hh : Tendsto (fun r => C*(2*r)^l) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hi : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul 2
    simpa [zero_rpow hl.ne'] using (hi.rpow_const (Or.inr hl.le)).const_mul C
  obtain ⟨r,⟨hd,he⟩,hr,hu,hg⟩ := ((error_eventually hν).and
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1/2 from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))).and
      (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/512)))))).exists
  obtain ⟨z,hz,h⟩ := ae_rect hd hC
  have hp : 0 < r := hr
  have h₀ : r < 1/2 := hu
  exact (not_le_of_gt hg) (((he z hz).trans (error_low hν (on_strip (substrip hd hz)).1 hp
    z.2)).trans (h (2*r) ⟨by linarith,by linarith⟩))

end Coupling

end
end LSV.Calibration.CIR
