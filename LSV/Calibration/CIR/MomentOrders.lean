/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainPowers

/-!
# The parameters in (56) and the spatial threshold of Theorem 3
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le radius_limit)
namespace Truncated
variable {ν b r t x y α d p : ℝ} {k : ℕ}


def surplus (b α p : ℝ) := α*(1-1/b)-1/b-2/p

structure Orders (ν b : ℝ) where
  α : ℝ
  k : ℕ
  index : 0 < ν
  high : 3 < b
  range : α ∈ Ioo (1/(b-1)) (min (1/2) ν)
  large : 2 < (k:ℝ)
  flux : α < Gain.delta k
  smoothing : α < 2*ν*Gain.delta k
  room : 2/b+2/(k:ℝ) < 1
  spatial : 0 < surplus b α k

theorem range_iff (hν : 0 < ν) (hb : 1 < b) :
    1/(b-1) < min (1/2) ν ↔ max 3 (1+1/ν) < b := by
  rw [lt_min_iff,max_lt_iff,div_lt_div_iff₀ (sub_pos.mpr hb) two_pos,
    div_lt_iff₀ (sub_pos.mpr hb),← lt_sub_iff_add_lt',div_lt_iff₀ hν]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem orders (hν : 0 < ν) (hb : max 3 (1+1/ν) < b) : Nonempty (Orders ν b) := by
  have hh := (max_lt_iff.mp hb).1
  have hp : 0 < b := by linarith
  obtain ⟨α,ha,ha'⟩ := exists_between ((range_iff hν (by linarith : 1 < b)).mpr hb)
  obtain ⟨hu,hv⟩ := lt_min_iff.mp ha'
  have hg : 0 < α*(1-1/b)-1/b := by
    field_simp
    linarith only [(div_lt_iff₀ (by linarith : 0 < b-1)).mp ha]
  have hl : 0 < 1-2/b := by
    rw [sub_pos,div_lt_iff₀ hp]; linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (max (max 2 (1/(1/2-α))) (max (2*ν/(ν-α))
    (max (2/(1-2/b)) (2/(α*(1-1/b)-1/b)))))
  simp only [max_lt_iff] at hk
  obtain ⟨⟨h₀,h₁⟩,h₂,h₃,h₄⟩ := hk
  have hk₀ := two_pos.trans h₀
  refine ⟨α,k,hν,hh,⟨ha,ha'⟩,h₀,?_,?_,?_,?_⟩
  · rw [Gain.delta,lt_sub_comm,div_lt_iff₀ hk₀]
    linarith only [(div_lt_iff₀ (sub_pos.mpr hu)).mp h₁]
  · unfold Gain.delta
    field_simp
    linarith only [(div_lt_iff₀ (sub_pos.mpr hv)).mp h₂]
  · rw [← lt_sub_iff_add_lt',div_lt_iff₀ hk₀]
    linarith only [(div_lt_iff₀ hl).mp h₃]
  rw [surplus,sub_pos,div_lt_iff₀ hk₀]
  linarith only [(div_lt_iff₀ hg).mp h₄]

namespace Orders
variable (R : Orders ν b)

theorem α_pos : 0 < R.α :=
  (one_div_pos.mpr (by linarith [R.high])).trans R.range.1

include R in
theorem b_pos : 0 < b := by linarith [R.high]

theorem k_pos : 0 < (R.k:ℝ) := two_pos.trans R.large

theorem balance :
    ∃ γ ε : ℝ, 0 < ε ∧ (1+R.α)/2 < γ ∧ γ*(1+ε) < 1/2+ν*Gain.delta R.k := by
  obtain ⟨γ,hg,hg'⟩ := exists_between (show (1+R.α)/2 < 1/2+ν*Gain.delta R.k by
    linarith [R.smoothing])
  have hp : 0 < γ := by linarith [R.α_pos]
  obtain ⟨ε,he,he'⟩ := exists_between (div_pos (sub_pos.mpr hg') hp)
  exact ⟨γ,ε,he,hg,by linarith [(lt_div_iff₀ hp).mp he']⟩

end Orders

end Truncated
end
end LSV.Calibration.CIR
