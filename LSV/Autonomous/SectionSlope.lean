/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.Selection

/-!
# Spatial representatives of log variance on compact factor sets
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

private theorem lip_of_deriv {f g : ℝ → ℝ} {C : ℝ}
    (hac : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x ∂volume, deriv f x = g x) (hb : ∀ᵐ x ∂volume, |g x| ≤ C) (x y : ℝ) :
    |f x - f y| ≤ C * |x-y| := by
  have he : ∀ᵐ z ∂volume, z ∈ uIoc y x → ‖deriv f z‖ ≤ C := by
    filter_upwards [hd,hb] with z hz hz' _
    rwa [Real.norm_eq_abs,hz]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const_ae he
  rw [(hac y x).integral_deriv_eq_sub,Real.norm_eq_abs] at hi
  exact hi

theorem RegularTime.log_price_slope {t : ℝ} (ht : t ∈ Icc 0 d.T) (h : RegularTime B A t) :
    ∃ E : Set ℝ, (∀ᵐ x ∂volume, x ∈ E) ∧ ∀ x ∈ E, ∀ y ∈ E,
      |log (d.a (t,x)) - log (d.a (t,y))| ≤ |A.K| / A.amin * |x-y| := by
  have ha := h.derivative.log_of_lower A.amin_pos (fun x => (A.bounds _ ht x).1)
  obtain ⟨f,he,_,hac,hd⟩ := ha.line
  have hb : ∀ᵐ x ∂volume, |A.ax (t,x)/d.a (t,x)| ≤ |A.K| / A.amin := by
    filter_upwards [h.sections] with x hx
    rw [abs_div,abs_of_pos (A.amin_pos.trans_le (A.bounds _ ht x).1)]
    exact div_le_div₀ (abs_nonneg _) (hx.2.1.trans (le_abs_self _)) A.amin_pos (A.bounds _ ht x).1
  refine ⟨_,he,fun x hx y hy => ?_⟩
  change f x = log (d.a (t,x)) at hx
  change f y = log (d.a (t,y)) at hy
  rw [← hx,← hy]
  exact lip_of_deriv hac (hd.mono fun _ hz => hz.deriv) hb x y

/-- At fixed time, a full joint set on which pairs with common factor can
be compared. No implication about a product law for the two prices is used. -/
theorem Bounds.logV_slope (B : Bounds P D) {L : Set ℝ} (hl : IsCompact L) (hi : L ⊆ d.I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 d.T, B.PriceTime t →
      ∃ E : Set (ℝ × ℝ), (∀ᵐ z ∂d.plane, z ∈ E) ∧
        ∀ y ∈ L, ∀ x x' : ℝ, (x,y) ∈ E → (x',y) ∈ E →
        |log (d.V (t,x,y)) - log (d.V (t,x',y))| ≤ C * |x-x'| := by
  obtain ⟨M,hM,hm⟩ := P.local_R hl hi
  let C := sqrt (2*B.C*M)
  refine ⟨C,sqrt_nonneg _,fun t ht h => ?_⟩
  let f (z : ℝ × ℝ) := log (d.V (t,z.2,z.1))
  let g (z : ℝ × ℝ) := D.l (t,z.2,z.1)
  have hf : Measurable f := (d.mV.comp (measurable_const.prodMk measurable_swap)).log
  have hg : Measurable g := D.ml.comp (measurable_const.prodMk measurable_swap)
  obtain ⟨F,hF,hrep⟩ := LSV.exists_measurable_weak_moment_representative f g hf hg
  have hb : ∀ᵐ y ∂d.factor, ∀ᵐ x ∂volume, D.l (t,x,y)^2 ≤ (2*B.C)*P.R (t,y) := by
    apply (Measure.ae_ae_comm ?_).mp
    · filter_upwards [h.1] with x hx
      filter_upwards [hx.2.2] with y hy
      linarith only [hy,sq_nonneg (D.drift (t,x,y)),sq_nonneg (D.mixed (t,x,y))]
    exact measurableSet_le ((D.ml.comp (measurable_const.prodMk measurable_id)).pow_const 2)
      (measurable_const.mul (P.mR.comp (measurable_const.prodMk measurable_snd)))
  let E := {z : ℝ × ℝ | f z.swap = F z.swap ∧
    (z.2 ∈ L → ∀ u v : ℝ, |F (z.2,u) - F (z.2,v)| ≤ C * |u-v|)}
  have he : ∀ᵐ z ∂d.plane, f z.swap = F z.swap := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hf.comp measurable_swap) (hF.comp measurable_swap))).mpr
    apply (Measure.ae_ae_comm (p := fun x y => f (y,x) = F (y,x)) (measurableSet_eq_fun
      (hf.comp measurable_swap) (hF.comp measurable_swap))).mpr
    exact h.2.mono fun y hy => (hrep y hy.weak).1
  have hc : ∀ᵐ y ∂d.factor, y ∈ L → ∀ u v : ℝ, |F (y,u) - F (y,v)| ≤ C * |u-v| := by
    filter_upwards [h.2,hb] with y hy hb' hy'
    obtain ⟨_,hac,hd⟩ := hrep y hy.weak
    apply lip_of_deriv hac hd
    filter_upwards [hb'] with x hx
    exact Real.le_sqrt_of_sq_le ((sq_abs _).le.trans (hx.trans
      (mul_le_mul_of_nonneg_left (hm _ ht _ hy') (by have := B.positive; positivity))))
  refine ⟨E,he.and (Measure.quasiMeasurePreserving_snd.ae hc),fun y hy x x' hx hx' => ?_⟩
  exact (show |f (x,y).swap - f (x',y).swap| ≤ _ by rw [hx.1,hx'.1]; exact hx.2 hy x x')

end
end LSV.Interval
