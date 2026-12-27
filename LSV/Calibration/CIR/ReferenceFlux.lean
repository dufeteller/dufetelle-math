/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceRegular

/-!
# Derivatives of price convolutions via the logarithmic flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)

open V5 (mesh mesh_pos mesh_limit weighted weighted_bdd weighted_dx weighted_eq)


variable {t : ℝ}

theorem reflected (hc : ContDiff ℝ ∞ k) (x : ℝ) :
    SectionDerivative univ (fun y => k (x-y)) (fun y => -deriv k (x-y)) := by
  apply SectionDerivative.smooth_line ((hc.comp (contDiff_const.sub contDiff_id)).of_le (by simp))
  intro y
  simpa only [Function.comp_def,id_eq,mul_neg,mul_one] using
    (((hc.differentiable (by simp) (x-y)).hasDerivAt).comp y ((hasDerivAt_id' y).const_sub x))

theorem average_parts (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) (ht : t ∈ Ioc 0 d.T)
    (hd : SectionDerivative univ (fun y => q.q (t,y)*f (t,y)) (fun y => q.q (t,y)*g (t,y)))
    (hf : Integrable (fun y => f (t,y)) (Q t : Measure ℝ))
    (hg : Integrable (fun y => g (t,y)) (Q t : Measure ℝ)) (x : ℝ) :
    averageLaw Q (deriv k) f (t,x) = averageLaw Q k g (t,x) := by
  have he := Score.line_parts q ht hd (reflected hc x)
    ((convolution_integrable hc.continuous hk hf x).congr (ae_of_all _ fun _ => mul_comm ..))
    ((convolution_integrable hc.continuous hk hg x).congr (ae_of_all _ fun _ => mul_comm ..))
    (((convolution_integrable (contDiff_infty_iff_deriv.mp hc).2.continuous hk.deriv hf x).neg).congr
      (ae_of_all _ fun _ => by simp only [Pi.neg_apply,neg_mul,mul_comm]))
  simp only [mul_neg,integral_neg,neg_inj] at he
  unfold averageLaw scalarMeasureConvolution
  simp_rw [mul_comm (deriv k _),mul_comm (k _)]
  exact he

structure Section (d : V5.Data) (q : PriceDensity d.T Q) (t : ℝ) : Prop where
  good : Score.Good d q t
  slope : SectionDerivative univ (fun y => q.q (t,y)) (fun y => q.q (t,y)*q.score (t,y))
  first : Integrable (fun y => q.score (t,y)) (Q t : Measure ℝ)
  flux : Integrable (fun y => Score.J d q (t,y)) (Q t : Measure ℝ)

include H hQ in
theorem sections : ∀ᵐ t ∂times d.T, Section d q t := by
  have hi := first_moment H q hQ
  filter_upwards [Score.good H q hQ,Score.integrable_J H q hQ,
    (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi |>.1,
    ae_mono (Measure.restrict_mono_set _ Ioc_subset_Icc_self)
      (H.scalar_regular hQ q).w11] with t hs hj hv he
  exact ⟨hs,he.2.2,hv,hj⟩

variable {q}

theorem Section.unit_parts (h : Section d q t) (hc : ContDiff ℝ ∞ k)
    (hk : HasCompactSupport k) (x : ℝ) :
    averageLaw Q (deriv k) (fun _ => 1) (t,x) = averageLaw Q k q.score (t,x) :=
  average_parts q hc hk h.good.1 (by simpa only [mul_one] using h.slope)
    (integrable_const _) h.first x

theorem Section.flux_parts (h : Section d q t) (hc : ContDiff ℝ ∞ k)
    (hk : HasCompactSupport k) (x : ℝ) :
    averageLaw Q (deriv k) H.elliptic.coeff (t,x) =
      averageLaw Q k (Score.J d q) (t,x) - averageLaw Q k H.elliptic.coeff (t,x) := by
  let a := H.elliptic.coeff
  have ha := section_integrable H.elliptic.coeff_bdd t (Q t)
  have hd : SectionDerivative univ (fun y => q.q (t,y)*a (t,y))
      (fun y => q.q (t,y)*(Score.J d q (t,y)-a (t,y))) := by
    refine h.good.2.replace (ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_) <;> dsimp only <;>
      rw [show a (t,y) = _ from H.elliptic.coeff_eq (Ioc_subset_Icc_self h.good.1) y] <;> ring
  have he := average_parts (f := a) (g := fun w => Score.J d q w - a w)
    q hc hk h.good.1 hd ha (h.flux.sub ha) x
  refine he.trans ?_
  unfold averageLaw scalarMeasureConvolution
  rw [← integral_sub (convolution_integrable hc.continuous hk h.flux x)
    (convolution_integrable hc.continuous hk ha x)]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_sub ..)

theorem Section.rate_eq (h : Section d q t) (hδ : 0 < δ) (x : ℝ) :
    rate H Q δ (t,x) = averageLaw Q (deriv (kernel δ)) (Score.J d q) (t,x) / 2 := by
  rw [rate,weighted,Section.flux_parts H h (contDiff_infty_iff_deriv.mp (kernel_smooth δ)).2
    (kernel_compact hδ).deriv,sub_add_cancel]


end Fisher

end
end LSV.Calibration.CIR
