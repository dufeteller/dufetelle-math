/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FibrePowers

/-!
# Power bounds for the true logarithmic derivatives

Centring an integrable random variable costs at most a factor two
in norm. The score of the scalar marginal is put back only after
this centring. In particular no derivative of a conditional moment
appears in these bounds.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type*} [Fintype ι] {r : ℝ}

private theorem power_add (hr : 1 < r) (s u : ℝ) :
    |s + u|^r ≤ 2^(r-1) * (|s|^r + |u|^r) := by
  refine (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le s u) (zero_le_one.trans hr.le)).trans ?_
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
    (⟨|s|,abs_nonneg _⟩ : NNReal) (⟨|u|,abs_nonneg _⟩ : NNReal) hr.le

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d) (v : ι → ℝ)

def centeredDx (x y : ℝ) :=
  testDx (potentialTest φ v A.scale) (x,y) - A.firstMean φ v x

def jointScore (x S y : ℝ) := S + A.centeredDx φ v x y

def scorePowers (r x S y : ℝ) :=
  |A.t * A.jointScore φ v x S y|^r + |A.t * A.factorScore φ v x y|^r

theorem centered_slow (x : ℝ) : P.Slow A.t (A.centeredDx φ v x) :=
  (Potential.Slow.test P A.ht _ x).sub (Potential.Slow.const P A.ht _)

theorem score_measurable (r x S : ℝ) : Measurable (A.scorePowers φ v r x S) :=
  (((measurable_const.add (A.centered_slow φ v x).measurable).const_mul
    A.t).norm.pow_const r).add
      (((A.factorScore_slow φ v x).measurable.const_mul A.t).norm.pow_const r)

theorem recenter_powers (hr : 1 < r) (x S : ℝ)
    (hi : Integrable (A.tiltedPowers φ v r x) (A.fibre v x).law) :
    let m := (A.fibre v x).law
    Integrable (A.scorePowers φ v r x S) m ∧
    (∫ y, A.scorePowers φ v r x S y ∂m) ≤
      2^(r-1)*|A.t*S|^r + (2^(r-1)*2^r+1)*(∫ y, A.tiltedPowers φ v r x y ∂m) := by
  intro m
  let f (y : ℝ) := A.t * A.centeredDx φ v x y
  let c := A.t * A.shift φ v x
  let g := A.tiltedPowers φ v r x
  have hf : Integrable f m :=
    (A.fibre v x).integrable_slow ((A.centered_slow φ v x).const_mul A.ht _)
  have he : (∫ y, f y ∂m) = 0 := by
    unfold f centeredDx
    rw [integral_const_mul,integral_sub (test_integrable _ _ _) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    exact mul_eq_zero_of_right _ (sub_self _)
  have hb (y : ℝ) : |f y-c|^r ≤ g y := by
    have hu : f y-c = A.t * A.priceScore φ v x y := by
      unfold f c centeredDx shift priceScore
      ring
    rw [hu]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hj : Integrable (fun y => |f y-c|^r) m := by
    refine hi.mono' ((hf.aemeasurable.sub aemeasurable_const).norm.pow_const r).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => (Real.norm_of_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _)).trans_le (hb y)
  obtain ⟨_,hk,hk'⟩ := recenter_score hr f c hf he hj
  have hu := hk'.trans (mul_le_mul_of_nonneg_left (integral_mono hj hi hb) (by positivity))
  let G (y : ℝ) := 2^(r-1) * (|A.t*S|^r + |f y|^r) + g y
  have hi' : Integrable (fun _ : ℝ => |A.t*S|^r) m := integrable_const _
  have hG : Integrable G m := (((hi'.fun_add hk).const_mul _).fun_add hi)
  have hl (y : ℝ) : A.scorePowers φ v r x S y ≤ G y := by
    have hh : A.t * A.jointScore φ v x S y = A.t*S + f y := mul_add _ _ _
    rw [scorePowers,hh]
    exact add_le_add (power_add hr _ _) (le_add_of_nonneg_left
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hs : Integrable (A.scorePowers φ v r x S) m := by
    refine hG.mono' (A.score_measurable φ v r x S).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => (Real.norm_of_nonneg (show 0 ≤ A.scorePowers φ v r x S y by
      unfold scorePowers; positivity)).trans_le (hl y)
  refine ⟨hs,(integral_mono hs hG hl).trans ?_⟩
  unfold G g
  rw [integral_add ((hi'.fun_add hk).const_mul _) hi,integral_const_mul,integral_add hi' hk,
    integral_const,probReal_univ,one_smul]
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)^(r-1))]

end Family

theorem Bounds.score_powers (H : Target d) (hr : B.Allows r) :
    ∃ C K M : ℝ, 0 < C ∧ 0 < K ∧ 0 < M ∧
    ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → InteriorTest d)
      (v : ι → ℝ) (x S : ℝ), let m := (A.fibre v x).law
      Integrable (A.scorePowers φ v r x S) m ∧
      (∫ y, A.scorePowers φ v r x S y ∂m) ≤
        C*(A.t^2*(∫ y, A.dissipation φ v x y ∂m)) +
        K*(∫ y, P.R (A.t,y) ∂m) + M*|A.t*S|^r := by
  obtain ⟨C,K,hC,hK,h⟩ := Bounds.tilted_powers H hr
  let a := (2:ℝ)^(r-1)
  let b := a*2^r+1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b*C,b*K,a,by positivity,by positivity,ha,?_⟩
  intro ι _ A φ v x S m
  obtain ⟨hi,he⟩ := h ι A φ v x
  obtain ⟨hj,hj'⟩ := A.recenter_powers φ v hr.1 x S hi
  refine ⟨hj,hj'.trans ?_⟩
  have hu := mul_le_mul_of_nonneg_left he hb.le
  dsimp only [b,a,m] at *
  linarith only [hu]

end
end LSV.Interval
