/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.Gaussian

/-!
# A single potential and all orders for the real factor
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

namespace RealProfile
open Gaussian
variable {d : Model} {J : Sections d d.eta} (H : RealProfile J) {l : ℝ}

def decay (l : ℝ) := 2*H.B + H.L^2*(1+2*l)

theorem decay_nonneg (hl : 0 < l) : 0 ≤ H.decay l := by
  have := H.Bpos
  unfold decay
  positivity

theorem lower (hl : 0 < l) {t : ℝ} (ht : t ∈ Icc 0 d.T) (y : ℝ) :
    1+rate l (H.decay l) d.T*y^2 ≤ U l (H.decay l) (t,y) := by
  have h := (sandwich hl (H.decay_nonneg hl) ht).1
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg y)
  unfold U q
  exact le_trans (by linarith [pos hl (H.decay l) t]) (add_one_le_exp (rate l (H.decay l) t*(1+y^2)))

def potential (hl : 0 < l) : Potential d where
  U := U l (H.decay l)
  Ut := Ut l (H.decay l)
  Uy := Uy l (H.decay l)
  Uyy := Uyy l (H.decay l)
  R := U l (H.decay l)
  mU := by unfold U q rate; fun_prop
  mt := by unfold Ut U q rate; fun_prop
  my := by unfold Uy U q rate; fun_prop
  myy := by unfold Uyy U q rate; fun_prop
  mR := by unfold U q rate; fun_prop
  continuous := by
    intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · unfold U q rate; fun_prop
    · unfold Ut U q rate; fun_prop
    · unfold Uy U q rate; fun_prop
    · unfold Uyy U q rate; fun_prop
  dt := fun t _ y _ => (Gaussian.dt _ _ t y).hasDerivWithinAt
  dy := fun t _ y _ => Gaussian.dy _ _ t y
  dyy := fun t _ y _ => Gaussian.dyy _ _ t y
  c := rate l (H.decay l) d.T
  C := 1
  c_pos := pos hl _ _
  C_pos := one_pos
  lower := fun _ ht y _ => H.lower hl ht y
  upper := fun _ _ _ _ => le_rfl
  drift := by
    intro t ht x y hy
    rw [one_mul]
    exact add_le_of_nonpos_left (generator hl (H.decay_nonneg hl) ht (d.eta_pos _ ht _ _ hy)
      (H.diffusion (t,x,y) ⟨ht,hy⟩) (H.drift (t,x,y) ⟨ht,hy⟩) rfl)
  proper := by
    intro N
    let c := rate l (H.decay l) d.T
    refine ⟨Icc (-√(N/c)) (√(N/c)),isCompact_Icc,by rw [H.line]; exact subset_univ _,?_⟩
    intro t ht y _ hu
    have hh := (H.lower hl ht y).trans hu
    have hc : 0 < c := pos hl _ _
    have hs : y^2 ≤ N/c := (le_div_iff₀ hc).mpr (by dsimp only [c]; linarith)
    exact ⟨neg_le.mp (le_sqrt_of_sq_le (by simpa only [neg_sq] using hs)), le_sqrt_of_sq_le hs⟩
  envelope := by
    intro ε he
    have hK := H.decay_nonneg hl
    exact ⟨(5+H.decay l+4*l)*(2/ε)^2,by positivity,fun _ ht y _ => envelope hl hK he ht y⟩

theorem subgaussian (hl : 0 < l) {S : Set Point} (hs : S ⊆ d.domain) {f : Point → ℝ}
    (hf : G0 S f) : Rate S (weight (H.potential hl)) f 0 := by
  intro ε he
  have hp := pos hl (H.decay l) d.T
  obtain ⟨A,hA,hf⟩ := hf (ε * rate l (H.decay l) d.T) (mul_pos he hp)
  refine ⟨A,hA,fun w hw => (hf w hw).trans (mul_le_mul_of_nonneg_left ?_ hA.le)⟩
  rw [max_eq_right (weight_one _ _ (hs hw)),zero_add]
  change _ ≤ (exp (rate l (H.decay l) w.1 * (1+w.2.2^2))) ^ ε
  rw [← exp_mul,exp_le_exp]
  have h := (sandwich hl (H.decay_nonneg hl) (hs hw).1).1
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg w.2.2)
  nlinarith [mul_le_mul_of_nonneg_left hh he.le, mul_pos he (pos hl (H.decay l) w.1)]

def costs (hl : 0 < l) : Costs (H.potential hl) J 0 0 0 where
  S := H.S
  subset := H.subset
  full := H.full
  na := le_rfl
  nv := le_rfl
  ni := le_rfl
  drift := H.subgaussian hl (Subset.rfl) H.drift_abs
  diff := Rate.bounded H.L fun w hw => by
    rw [abs_of_pos (d.eta_pos _ hw.1 _ _ hw.2)]
    exact H.diffusion _ hw
  inv := H.subgaussian hl (Subset.rfl) H.reciprocal
  variance := H.subgaussian hl (Subset.rfl) H.variance
  reciprocal := H.subgaussian hl (Subset.rfl) H.inverse
  price := H.subgaussian hl H.subset H.lx
  factor := H.subgaussian hl H.subset H.sy
  mixed := by
    have hr : Rate H.S (weight (H.potential hl)) d.rho 0 := Rate.bounded d.rhoStar
      (fun w hw => d.correlation _ (H.subset hw).1 _ _ (H.subset hw).2)
    have hη : Rate H.S (weight (H.potential hl)) d.eta 0 := Rate.bounded H.L fun w hw => by
      rw [abs_of_pos (d.eta_pos _ (H.subset hw).1 _ _ (H.subset hw).2)]
      exact H.diffusion _ (H.subset hw)
    exact (((H.subgaussian hl H.subset H.ry).left hη).add
      (hr.left (H.subgaussian hl H.subset H.sy))).add
        (((hr.left hη).left (H.subgaussian hl H.subset H.ly)).divConst 2)

theorem initial (hl : 0 < l) {μ : ProbabilityMeasure (ℝ × ℝ)}
    (hx : Integrable (fun w => Real.exp w.1) (μ : Measure (ℝ × ℝ)))
    (hy : Integrable (fun w => Real.exp (2*l*w.2^2)) (μ : Measure (ℝ × ℝ))) :
    (H.potential hl).Initial μ := by
  refine ⟨ae_of_all _ (fun _ => by rw [H.line]; exact mem_univ _),hx,?_⟩
  apply (hy.const_mul (exp l)).mono'
    (((H.potential hl).mU.comp (measurable_const.prodMk measurable_snd)).aestronglyMeasurable)
  refine ae_of_all _ fun w => ?_
  change ‖exp (l*exp (-H.decay l*0)*(1+w.2^2))‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_zero,exp_zero,mul_one,← exp_add,exp_le_exp]
  nlinarith [mul_nonneg hl.le (sq_nonneg w.2)]

theorem bounds (hl : 0 < l) :
    ∃ B : Bounds (H.potential hl) J.dirs, B.betaMax = ⊤ :=
  (H.costs hl).assemble 2 ⊤ (by norm_num) (WithTop.coe_lt_top _) (by norm_num)
    (by norm_num) (by intro β _ _; simp)

end RealProfile

end
end LSV.Interval.Corollaries
