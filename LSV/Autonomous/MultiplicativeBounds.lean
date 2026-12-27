/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.Multiplicative
import LSV.Corollaries.Costs

/-!
# Polynomial orders for a multiplicative factor, including inverse volatility
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
open Corollaries Corollaries.Powers
namespace Multiplicative
variable (H : Multiplicative) {m y : ℝ}

variable (hm : 2 < m)

theorem power_rate {f : Point → ℝ} (hf : ∀ w ∈ H.model.domain, 0 < f w)
    (hb : ∀ w ∈ H.model.domain, f w ^ m ≤ weight (H.potential hm) w) :
    Rate H.model.domain (weight (H.potential hm)) f (1/m) := by
  intro ε he
  refine ⟨1,one_pos,fun w hw => ?_⟩
  have hh := weight_one (H.potential hm) w hw
  rw [abs_of_pos (hf _ hw),one_mul,max_eq_right hh]
  exact (Series.root_le (hf _ hw) (by linarith : 0 < m) (hb _ hw)).trans
    (rpow_le_rpow_of_exponent_le hh (le_add_of_nonneg_right he.le))

theorem direct_rate : Rate H.model.domain (weight (H.potential hm)) H.model.V (1/m) :=
  H.power_rate hm (fun _ hw => hw.2) (fun _ hw => large hw.2)

theorem inv_rate : Rate H.model.domain (weight (H.potential hm)) (fun w => (H.model.V w)⁻¹) (1/m) := by
  have h (w : Point) (hw : w ∈ H.model.domain) : 0 < H.model.V w := hw.2
  refine H.power_rate hm (fun _ hw => inv_pos.mpr (h _ hw)) (fun w hw => ?_)
  rw [inv_rpow (h _ hw).le,← Real.rpow_neg (h _ hw).le]
  exact small hw.2

theorem drift_rate :
    Rate H.model.domain (weight (H.potential hm)) H.jet.dirs.drift (1/m) := by
  have hs := H.hs
  have hp : 0 ≤ 1/m := by
    have : 0 < m := by linarith
    positivity
  have hc : Rate H.model.domain (weight (H.potential hm)) (fun _ => H.κ/H.σ + H.σ) (1/m) :=
    (Rate.const _).weaken hp
  apply (((H.inv_rate hm).scale (H.κ*H.θ/H.σ)).sub hc).mono
  intro w hw
  have hy : 0 < w.2.2 := hw.2
  rw [H.jet.drift hw]
  change |H.κ*(H.θ-w.2.2)*(H.σ*w.2.2)⁻¹-H.σ| ≤ |H.κ*H.θ/H.σ * w.2.2⁻¹ - (H.κ/H.σ+H.σ)|
  apply le_of_eq
  congr 1
  field_simp
  ring

theorem mixed_rate :
    Rate H.model.domain (weight (H.potential hm)) H.jet.dirs.mixed 0 := by
  refine Rate.bounded (3*H.σ/2) (fun w hw => ?_)
  have hy : 0 < w.2.2 := hw.2
  have he : H.jet.dirs.mixed w = 3*H.σ/2 * H.ρ (w.1,w.2.1) := by
    rw [H.jet.mixed hw]
    change 0*(H.σ*w.2.2) + H.ρ (w.1,w.2.1)*H.σ +
      H.ρ (w.1,w.2.1)*(H.σ*w.2.2)*w.2.2⁻¹/2 = _
    field_simp
    ring
  have hs := H.hs
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 3*H.σ/2)]
  exact mul_le_of_le_one_right (by positivity) ((H.corr _ hw.1 _).trans H.gap.le)

theorem characteristic_rate :
    Rate H.model.domain (weight (H.potential hm))
      (fun w => |H.model.b w| + H.model.eta w^2) (1/m+1/m) := by
  have hm' : 0 < m := by linarith
  have hp : 0 ≤ 1/m := by positivity
  have hb : Rate H.model.domain (weight (H.potential hm)) H.model.b (1/m) :=
    (((Rate.const H.θ).weaken hp).sub (H.direct_rate hm)).scale H.κ
  exact (hb.abs.weaken (le_add_of_nonneg_right hp)).add ((H.direct_rate hm).scale H.σ).sq

include hm in
theorem subcritical {β : ℝ} (hβ : β < m/2) :
    (1/m+1/m)*β < 1 := by
  have hm' : 0 < m := by linarith
  field_simp
  linarith

theorem powers {β : ℝ} (hb : 1 < β) (hb' : β < m/2) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc 0 H.model.T, ∀ x : ℝ,
      ∀ y ∈ H.model.I, ∀ z ∈ H.model.I,
        (H.model.eta (t,x,y))^(-2*β) + (H.model.V (t,x,y) / H.model.V (t,x,z))^β ≤
          B*((H.potential hm).R (t,y) + (H.potential hm).R (t,z)) := by
  have hp : 0 < β := by linarith
  have hm' : 0 < m := by linarith
  have hi : Rate H.model.domain (weight (H.potential hm)) (fun w => (H.model.eta w)⁻¹) (1/m) := by
    apply ((H.inv_rate hm).scale H.σ⁻¹).mono
    intro w _
    change |(H.σ*w.2.2)⁻¹| ≤ |H.σ⁻¹ * w.2.2⁻¹|
    rw [mul_inv]
  have hη (w : Point) (hw : w ∈ H.model.domain) : 0 < H.model.eta w :=
    H.model.eta_pos _ hw.1 _ _ hw.2
  have hV (w : Point) (hw : w ∈ H.model.domain) : 0 < H.model.V w := hw.2
  have hs := subcritical hm hb'
  obtain ⟨C,hC,hc⟩ := (hi.power (by positivity : 0 ≤ 2*β)
    (fun w hw => (inv_pos.mpr (hη w hw)).le)).linear (by linarith) (weight_one _)
  obtain ⟨B,hB,hb''⟩ := ((H.direct_rate hm).power hp.le (fun w hw => (hV w hw).le)).pair
    ((H.inv_rate hm).power hp.le (fun w hw => (inv_pos.mpr (hV w hw)).le))
    (by positivity) (by positivity) (by linarith) (weight_one _) (weight_one _)
  refine ⟨C+B,by positivity,fun t ht x y hy z hz => ?_⟩
  have hw : (t,x,y) ∈ H.model.domain := ⟨ht,hy⟩
  have hu : (t,x,z) ∈ H.model.domain := ⟨ht,hz⟩
  rw [add_mul,neg_mul,rpow_neg (hη _ hw).le,← Real.inv_rpow (hη _ hw).le,
    div_eq_mul_inv (H.model.V _),Real.mul_rpow (hV _ hw).le (inv_pos.mpr (hV _ hu)).le]
  exact add_le_add ((hc _ hw).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right ((H.potential hm).R_pos ht hz).le) hC.le)) (hb'' _ hw _ hu)


theorem bounds :
    ∃ B : Bounds (H.potential hm) H.jet.dirs, B.betaMax = ↑(m/2) := by
  let h := (1+m/2)/2
  have hh : 1 < h := by unfold h; linarith
  have h' : h < m/2 := by unfold h; linarith
  have hm' : 0 < m := by linarith
  have hw := weight_one (H.potential hm)
  obtain ⟨C,hC,hc⟩ := ((H.characteristic_rate hm).power (zero_le_one.trans hh.le)
    (fun _ _ => by positivity)).linear (subcritical hm h') hw
  obtain ⟨D,hD,hd⟩ := ((H.drift_rate hm).sq.add ((H.mixed_rate hm).sq0.weaken
    (by positivity : 0 ≤ 1/m+1/m))).linear (by field_simp; linarith) hw
  refine ⟨⟨h,↑(m/2),hh,WithTop.coe_lt_coe.mpr h',C+D,by positivity,?_,?_,
    fun _ hb hb' => H.powers hm hb (WithTop.coe_lt_coe.mp hb')⟩,rfl⟩
  · intro t ht x y hy z hz
    refine (hc (t,x,y) ⟨ht,hy⟩).trans ?_
    have hp := ((H.potential hm).R_pos ht hy).le
    exact mul_le_mul (le_add_of_nonneg_right hD.le)
      (le_add_of_nonneg_right ((H.potential hm).R_pos ht hz).le) hp (by positivity)
  filter_upwards [ae_restrict_mem (domain_measurable H.model)] with w hw' z hz
  have h₀ : H.jet.dirs.l w = 0 := rfl
  rw [h₀,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,add_assoc]
  have hsum := add_le_add (hc w hw') (hd w hw')
  rw [← add_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right ((H.potential hm).R_pos hw'.1 hz).le) (by positivity))

theorem allows {B : Bounds (H.potential hm) H.jet.dirs} (hb : B.betaMax = ↑(m/2))
    (hr : 1 < r) (hr' : r < 2*m/(m+2)) : B.Allows r := by
  have hd : 0 < m+2 := by linarith
  have h' := (lt_div_iff₀ hd).mp hr'
  have hu : r < 2 := hr'.trans ((div_lt_iff₀ hd).mpr (by linarith))
  refine ⟨hr,hu,?_⟩
  rw [hb,WithTop.coe_lt_coe,div_lt_iff₀ (by linarith : 0 < 2-r)]
  linarith

end Multiplicative

end
end LSV.Interval
