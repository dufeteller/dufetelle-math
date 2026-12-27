/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarWindow
import LSV.Calibration.V5.ScoreCover

/-!
# Local weighted gradient bounds without lower bounds on the initial distribution
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}


variable {p R d θ B L D : ℝ} {z : Pt}

def scoreCost (p : ℝ) (q g : Field) (w : Pt) :=
  ENNReal.ofReal (|g w|^p / (q w)^(p-1))

theorem measurable_scoreCost {q g : Field} (hq : Measurable q) (hg : Measurable g) :
    Measurable (scoreCost p q g) :=
  (((continuous_abs.measurable.comp hg).pow_const p).div (hq.pow_const _)).ennreal_ofReal

def charge (p R B L θ : ℝ) := R^(p-1) * (L/B)^((p-1)/θ)
def rate (D d p L θ : ℝ) := D*d^3 / d^p * L^((p-1)/θ)

theorem charge_eq (hR : 0 < R) (hd : 0 < d) (hb : 0 < B) (hL : 0 < L)
    (p D θ : ℝ) :
    charge p R B L θ * (D*(d*R)^3*(B/R/(d*R))^p) =
      rate D d p L θ * (R^2/R^p) * B^(p-(p-1)/θ) := by
  unfold charge rate
  rw [Real.div_rpow hL.le hb.le,Real.div_rpow (by positivity) (by positivity),
    Real.div_rpow hb.le hR.le,Real.mul_rpow hd.le hR.le,
    Real.rpow_sub hR,Real.rpow_one,Real.rpow_sub hb]
  field_simp

theorem charged (hp : 1 < p) (hR : 0 < R) (hb : 0 < B) (hL : 0 < L)
    (hθ : 0 < θ) {q : ℝ} (hq : 0 < q) (he : B ≤ L * (R*q)^θ) (g : ℝ) :
    |g|^p/q^(p-1) ≤ charge p R B L θ * |g|^p := by
  have hh := score_compensation hp hθ hb hL (mul_pos hR hq) he g
  rw [Real.mul_rpow hR.le hq.le,div_mul_eq_div_div_swap] at hh
  exact ((div_le_iff₀ (rpow_pos_of_pos hR _)).mp hh).trans_eq (by unfold charge; ring)

theorem local_score {c C : ℝ} (G : Transitions a T c C) (hR : 0 < R)
    (hT : 2*R^2 ≤ T) (x : ℝ) (hz : z.1 ∈ band R) (hd : 0 < d) (hd' : d ≤ 1/4)
    (h : Comparable a R d L θ) (hL : 0 < L) (hp : 1 < p) (hθ : 0 < θ)
    (hθ' : 1-1/p < θ)
    {g : Field} (hg : Continuous g) (hD : 0 < D)
    (hi : ∀ B > 0, (∀ w ∈ slab z (d*R), start a x w ≤ B/R) →
      (∫ w in rect z (d*R/4), |g w|^p) ≤ D*(d*R)^3*(B/R/(d*R))^p) :
    (∫⁻ w in rect z (d*R/4), scoreCost p (start a x) g w) ≤
      ENNReal.ofReal (rate D d p L θ * (R^2/R^p) * (bell c C R x z.2)^(p-(p-1)/θ)) := by
  obtain ⟨B,hb,hu,hh,he⟩ := G.local_height hR hT x hz hd hd' h
  have h₀ : 0 ≤ charge p R B L θ := by unfold charge; positivity
  obtain ⟨Q,_,hl⟩ := G.laws x
  have hm : Continuous (fun w => |g w|^p) :=
    hg.abs.rpow_const (fun _ => Or.inr (by linarith))
  have hj := hm.continuousOn.integrableOn_compact (μ := volume) (rect_compact z (d*R/4))
  have hv : (∫⁻ w in rect z (d*R/4), scoreCost p (start a x) g w) ≤
      ∫⁻ w in rect z (d*R/4), ENNReal.ofReal (charge p R B L θ * |g w|^p) := by
    refine lintegral_mono_ae (((ae_restrict_mem (rect_compact z (d*R/4)).measurableSet).mono
      fun w hw => ?_))
    have hw' := slab_inner (mul_pos hd hR) z hw
    have ht := slab_time hd' hd hz hw'
    have hw₀ : w.1 ∈ Ioc 0 T := ⟨(show 0 < 3/4*R^2 by positivity).trans_le ht.1,ht.2.trans hT⟩
    exact ENNReal.ofReal_le_ofReal (charged hp hR hb hL hθ ((hl _ hw₀).pos w.2) (he w hw') _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hj.const_mul _)
    (ae_of_all _ fun w => mul_nonneg h₀ (rpow_nonneg (abs_nonneg _) _)), integral_const_mul] at hv
  refine hv.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hi B hb hh) h₀).trans ?_))
  rw [charge_eq hR hd hb hL]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hb.le hu (tail_exponent hp hθ').le)
    (by unfold rate; positivity)

end
end LSV.Calibration.V5
