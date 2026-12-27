/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FibreLoss
import LSV.Interval.Gradient

/-!
# Removing the two diffusion weights at all admissible exponents

The same time factor multiplies both scores. This puts the quadratic
term exactly at the scale of the gradient budget and leaves no time
singularity in the negative moments.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type*} [Fintype ι] {r : ℝ}

theorem Bounds.some_exponent (B : Bounds P D) : ∃ r : ℝ, B.Allows r := by
  have hh := B.one_lt
  have hp : 0 < 1+B.h := by linarith
  refine ⟨2*B.h/(1+B.h),(lt_div_iff₀ hp).mpr (by linarith),
    (div_lt_iff₀ hp).mpr (by linarith),?_⟩
  have he : 2*B.h/(1+B.h) / (2-2*B.h/(1+B.h)) = B.h := by
    have hu : 0 < 2-2*B.h/(1+B.h) := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
    rw [div_eq_iff hu.ne']
    field_simp
    ring
  rw [he]
  exact B.lt_max

private theorem score_power {a b w η : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hw : 0 < w) (hη : 0 < η) (hr : 1 < r) (hr' : r < 2) (t H g : ℝ) :
    |t*H|^r + |t*g|^r ≤
      (b⁻¹ + 1)*t^2 * ((sqrt (a*w)*H)^2 + (η*g)^2) +
      ((w⁻¹)^(r/(2-r)) + η^(-2*(r/(2-r)))) := by
  have hx := remove_weight hr hr' hw (t*H)
  have hy := remove_weight hr hr' (sq_pos_of_pos hη) (t*g)
  rw [inv_rpow hw.le,← rpow_neg hw.le,neg_mul,Real.rpow_neg hη.le,
    Real.rpow_mul hη.le,Real.rpow_two,← rpow_neg (sq_nonneg _),
    mul_pow (sqrt _),sq_sqrt (mul_pos (hb.trans_le ha) hw).le]
  have h₁ : 1 ≤ b⁻¹*a := (one_le_inv_mul₀ hb).mpr ha
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ t^2*w*H^2 by positivity)
  have h₃ : 0 ≤ t^2*a*w*H^2 := by have := hb.trans_le ha; positivity
  have h₄ : 0 ≤ b⁻¹*t^2*(η*g)^2 := by positivity
  linarith only [hx,hy,h₂,h₃,h₄]

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d) (v : ι → ℝ)

def tiltedPowers (r x y : ℝ) :=
  |A.t * A.priceScore φ v x y|^r + |A.t * A.factorScore φ v x y|^r

theorem tiltedPowers_measurable (r x : ℝ) : Measurable (A.tiltedPowers φ v r x) :=
  (((A.priceScore_slow φ v x).measurable.const_mul A.t).norm.pow_const r).add
    (((A.factorScore_slow φ v x).measurable.const_mul A.t).norm.pow_const r)

end Family

theorem Bounds.tilted_powers (H : Target d) (hr : B.Allows r) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → InteriorTest d)
      (v : ι → ℝ) (x : ℝ), let m := (A.fibre v x).law
      Integrable (A.tiltedPowers φ v r x) m ∧
      (∫ y, A.tiltedPowers φ v r x y ∂m) ≤
        C*A.t^2*(∫ y, A.dissipation φ v x y ∂m) + K*(∫ y, P.R (A.t,y) ∂m) := by
  obtain ⟨K,hK,h⟩ := B.normalized_moments _ hr.one_lt_ratio hr.2.2
  obtain ⟨M,hM,hη⟩ := B.powers _ hr.one_lt_ratio hr.2.2
  have hb := H.amin_pos
  let C := H.amin⁻¹+1
  refine ⟨C,K+2*M,by unfold C; positivity,by positivity,?_⟩
  intro ι _ A φ v x m
  let f := A.fibre v x
  have hR : Integrable (fun y => P.R (A.t,y)) m := f.integrable_R
  obtain ⟨_,_,hp,_,_,hi,_,hk⟩ := h A.t A.ht x m inferInstance f.supported hR
  have hj := f.integrable_slow (A.gradient_slow φ v B H x).2.2
  let G (y : ℝ) := C*A.t^2*A.dissipation φ v x y +
    (((d.weight A.t x m y)⁻¹)^(r/(2-r)) + 2*M*P.R (A.t,y))
  have hg : Integrable G m :=
    (hj.const_mul (C*A.t^2)).fun_add (hi.fun_add (hR.const_mul _))
  have he : ∀ᵐ y ∂m, A.tiltedPowers φ v r x y ≤ G y := by
    filter_upwards [f.supported] with y hy
    have hw : 0 < d.weight A.t x m y := div_pos (d.V_pos _ A.ht x _ hy) hp
    have hv := d.V_pos _ A.ht x _ hy
    have hu := hη A.t A.ht x y hy y hy
    rw [div_self hv.ne',one_rpow] at hu
    exact (score_power hb (H.bounds _ A.ht x).1 hw (d.eta_pos _ A.ht x _ hy)
      hr.1 hr.2.1 A.t (A.priceScore φ v x y) (A.factorScore φ v x y)).trans
        (add_le_add_right (add_le_add_right (by linarith only [hu] :
          d.eta (A.t,x,y)^(-2*(r/(2-r))) ≤ 2*M*P.R (A.t,y)) _) _)
  have ht : Integrable (A.tiltedPowers φ v r x) m := by
    refine hg.mono' (A.tiltedPowers_measurable φ v r x).aestronglyMeasurable ?_
    filter_upwards [he] with y hy
    exact (Real.norm_of_nonneg (show 0 ≤ A.tiltedPowers φ v r x y by
      unfold Family.tiltedPowers; positivity)).trans_le hy
  refine ⟨ht,(integral_mono_ae ht hg he).trans ?_⟩
  unfold G
  rw [integral_add (hj.const_mul _) (hi.fun_add (hR.const_mul _)),
    integral_add hi (hR.const_mul _),integral_const_mul,integral_const_mul]
  linarith only [hk]

end
end LSV.Interval
