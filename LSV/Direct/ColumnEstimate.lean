/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.PlaneTest
import LSV.Direct.ZeroBound

/-!
# Weighted action and parameter variation

The estimate for the mixed term spends one physical second moment of
the factor diffusion and one unit of calibrated mass. No inverse lower
bound on the conditional moment is needed.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}

private theorem mix_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a : ℝ) :
    |a| * sqrt (u*v) ≤ a^2*u + v := by
  rw [sqrt_mul hu,← mul_assoc]
  have h : (|a| * sqrt u)^2 = a^2*u := by rw [mul_pow,sq_abs,sq_sqrt hu]
  nlinarith only [h,sq_sqrt hv,sq_nonneg (|a| * sqrt u - sqrt v),
    mul_nonneg (sq_nonneg a) hu,hv]

namespace PlaneTest
variable (f : PlaneTest d)

def size (B : Bounds P D) (A : Target d) :=
  (1 + 2*B.C) * (‖f.dy.bounded‖ + ‖f.dy.dy.bounded‖) +
    A.amax * (‖f.dx.dx.bounded‖ + ‖f.dx.bounded‖) +
    (1+2*B.C) * (sqrt A.amax * ‖f.dx.dy.bounded‖)

theorem size_nonneg (B : Bounds P D) (A : Target d) : 0 ≤ f.size B A := by
  have := B.positive
  have := A.amin_pos.trans_le A.ordered
  unfold size
  positivity

theorem col_bound (B : Bounds P D) (A : Target d) (w : Point) (hw : w ∈ d.domain)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (j : FluxKind) :
    |f.col j w| * (match j with
      | .physical => u | .calibrated => v | .mixed => sqrt (u*v)) ≤
      f.size B A * (u*P.R (w.1,w.2.2)+v) := by
  have hC := B.positive
  have hA := A.amin_pos.trans_le A.ordered
  have hR := P.R_pos hw.1 hw.2
  have h := B.linear_R w hw
  have ha := A.abs_le _ hw.1 w.2.1
  have hη := (le_add_of_nonneg_left (abs_nonneg _)).trans h
  have hb := (le_add_of_nonneg_right (sq_nonneg _)).trans h
  have hf (g : PlaneTest d) : |g.φ w.2| ≤ ‖g.bounded‖ := g.bounded.norm_coe_le_norm _
  have hn := mul_nonneg hu hR.le
  unfold size
  cases j with
  | physical =>
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hu).trans ?_
    simp only [abs_mul,abs_div,abs_of_nonneg (sq_nonneg (d.eta w)),abs_of_pos (by norm_num : (0:ℝ)<2)]
    have he : d.eta w^2 / 2 ≤ (1+2*B.C)*P.R (w.1,w.2.2) := by linarith [sq_nonneg (d.eta w)]
    have hh := add_le_add (mul_le_mul hb (hf f.dy) (abs_nonneg _) (by positivity))
      (mul_le_mul he (hf f.dy.dy) (abs_nonneg _) (by positivity))
    apply (mul_le_mul_of_nonneg_right hh hu).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hn)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn)
    exact le_of_eq (by ring)
  | calibrated =>
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hv).trans ?_
    simp only [abs_mul,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have he : |d.a (w.1,w.2.1)| / 2 ≤ A.amax := by linarith
    have hh := add_le_add (mul_le_mul he (hf f.dx.dx) (abs_nonneg _) hA.le)
      (mul_le_mul he (hf f.dx) (abs_nonneg _) hA.le)
    apply (mul_le_mul_of_nonneg_right hh hv).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hv)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hv)
    exact le_of_eq (by ring)
  | mixed =>
    have hρ : |d.rho w| ≤ 1 := (d.correlation _ hw.1 w.2.1 _ hw.2).trans d.rho_lt.le
    have he := mix_le hu hv (d.eta w)
    have hm : |d.rho w| * |d.eta w| * sqrt (u*v) ≤ (1+2*B.C)*(u*P.R (w.1,w.2.2)+v) := by
      rw [mul_assoc]
      apply (mul_le_of_le_one_left (by positivity) hρ).trans
      apply he.trans
      linarith only [mul_le_mul_of_nonneg_right hη hu,mul_nonneg hC.le hv]
    simp only [col,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (add_nonneg hn hv))
    have hh := mul_le_mul hm (mul_le_mul (sqrt_le_sqrt ((le_abs_self _).trans ha))
      (hf f.dx.dy) (abs_nonneg _) (sqrt_nonneg _)) (by positivity) (by positivity)
    convert hh using 1 <;> ring

end PlaneTest

namespace Fibre
variable (f : Fibre P)

def productCol (g : PlaneTest d) (x : ℝ) (j : FluxKind) (y : ℝ) :=
  g.col j (f.t,x,y) * f.flux x j y

theorem column_control (B : Bounds P D) (A : Target d) (g : PlaneTest d) (x : ℝ) (j : FluxKind) :
    Integrable (f.productCol g x j) d.factor ∧
      (∫ y, ‖f.productCol g x j y‖ ∂d.factor) ≤
        g.size B A * ((∫ y, P.R (f.t,y) ∂f.law)+1) := by
  have hi := f.integrable_mul f.integrable_R
  have hv := f.unit_v B x
  have hj := (hi.add hv.integrable).const_mul (g.size B A)
  have he : ∀ᵐ y ∂d.factor, ‖f.productCol g x j y‖ ≤
      g.size B A * (f.u y * P.R (f.t,y) + f.v x y) := by
    filter_upwards [d.ae_factor,hv.positive,(f.subdensity B x j).positive] with y hy h' h''
    rw [productCol,Real.norm_eq_abs,abs_mul,abs_of_pos h'']
    have hh := g.col_bound B A (f.t,x,y) ⟨f.ht,hy⟩ (f.u_pos y).le h'.le j
    cases j <;> exact hh
  have hm := (g.col_measurable j).comp
    (measurable_const (a := f.t) |>.prodMk (measurable_const (a := x) |>.prodMk
      (measurable_id (α := ℝ))))
  have hg : Integrable (f.productCol g x j) d.factor :=
    hj.mono' (hm.aestronglyMeasurable.mul (f.subdensity B x j).integrable.aestronglyMeasurable) he
  refine ⟨hg,(integral_mono_ae hg.norm hj he).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hv.integrable,hv.mass,f.average]

end Fibre

end
end LSV.Interval
