/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Endpoints

/-!
# Weak products and integration by parts on the factor interval

A representative on compact subintervals suffices. The Borel field need
only decay almost everywhere. Besides the zero integral of its derivative
we retain a supremum estimate for the later entropy bound.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {J : Set ℝ} {f g F G : ℝ → ℝ}

theorem SectionDerivative.mul (h : SectionDerivative J f F) (k : SectionDerivative J g G) :
    SectionDerivative J (fun y => f y * g y) (fun y => F y * g y + f y * G y) := by
  obtain ⟨u,hu,hc,hd⟩ := h
  obtain ⟨v,hv,hc',hd'⟩ := k
  refine ⟨fun y => u y * v y,hu.mul hv,fun a ha b hb =>
    (hc a ha b hb).fun_mul (hc' a ha b hb),?_⟩
  filter_upwards [hu,hv,hd,hd'] with y h₁ h₂ h₃ h₄
  rw [← h₁,← h₂]
  exact h₃.mul h₄

def Potential.Decays (P : Potential d) (t : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ, ∀ᵐ y ∂d.factor, |f y| ≤ M * exp (-c * P.U (t,y))

private theorem vanishes {c M : ℝ} (hc : 0 < c) {u v : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (hv : ∀ n, |v n| ≤ M * exp (-c * u n)) :
    Tendsto v atTop (𝓝 0) := by
  have hh := (Real.tendsto_exp_atBot.comp
    (hu.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul M
  rw [mul_zero] at hh
  exact squeeze_zero_norm (fun n => hv n) hh

private theorem factor_increment (hc : ∀ a ∈ d.I, ∀ b ∈ d.I, AbsolutelyContinuousOnInterval F a b)
    (hd : ∀ᵐ y ∂d.factor, HasDerivAt F (g y) y)
    {a b : ℝ} (ha : a ∈ d.I) (hb : b ∈ d.I) (hab : a ≤ b) :
    (∫ y in Ioc a b, g y ∂d.factor) = F b - F a := by
  have hs : Ioc a b ⊆ d.I := Ioc_subset_Icc_self.trans (d.interval.out ha hb)
  rw [Model.factor,Measure.restrict_restrict_of_subset hs,← (hc a ha b hb).integral_deriv_eq_sub,
    intervalIntegral.integral_of_le hab]
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hs hd).mono
    fun _ hy => hy.deriv.symm)

theorem Potential.Decays.integral_derivative {t : ℝ} (ht : t ∈ Icc 0 d.T)
    (h : P.Decays t f) (hd : SectionDerivative d.I f g) (hi : Integrable g d.factor) :
    (∫ y, g y ∂d.factor) = 0 ∧ ∀ᵐ y ∂d.factor, |f y| ≤ ∫ z, |g z| ∂d.factor := by
  obtain ⟨F,he,hc,hg⟩ := hd
  obtain ⟨c,hc',M,hM⟩ := h
  obtain ⟨a,b,ha,hh,hl,hr⟩ := P.endpoints ht (he.and hM)
  have hlo : Tendsto (fun n => F (a n)) atTop (𝓝 0) := by
    refine vanishes (M := M) hc' hl (fun n => ?_)
    exact ((congrArg abs (ha n).2.2.2.1.1).trans_le (ha n).2.2.2.1.2)
  have hhi : Tendsto (fun n => F (b n)) atTop (𝓝 0) := by
    refine vanishes (M := M) hc' hr (fun n => ?_)
    exact ((congrArg abs (ha n).2.2.2.2.1).trans_le (ha n).2.2.2.2.2)
  constructor
  · let G (n : ℕ) := (Ioc (a n) (b n)).indicator g
    have hu : Tendsto (fun n => ∫ y, G n y ∂d.factor) atTop (𝓝 (∫ y, g y ∂d.factor)) := by
      refine tendsto_integral_of_dominated_convergence (fun y => ‖g y‖)
        (fun n => (hi.indicator measurableSet_Ioc).aestronglyMeasurable) hi.norm
        (fun n => ae_of_all _ fun y => ?_) ?_
      · by_cases hy : y ∈ Ioc (a n) (b n)
        · simp only [G,indicator_of_mem hy,le_refl]
        simp only [G,indicator_of_notMem hy,norm_zero,norm_nonneg]
      · filter_upwards [d.ae_factor] with y hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hh y hy] with n hn
        exact (indicator_of_mem (Ioo_subset_Ioc_self hn) g).symm
    have hv := hhi.sub hlo
    rw [sub_zero] at hv
    refine tendsto_nhds_unique hu (hv.congr' (Eventually.of_forall fun n => ?_))
    change F (b n) - F (a n) = ∫ y, (Ioc (a n) (b n)).indicator g y ∂d.factor
    rw [integral_indicator measurableSet_Ioc,
      factor_increment hc hg (ha n).1 (ha n).2.1 (ha n).2.2.1.le]
  · filter_upwards [d.ae_factor,he] with y hy he'
    rw [← he']
    have hv := (hhi.sub_const (F y)).abs
    rw [zero_sub,abs_neg] at hv
    apply le_of_tendsto hv
    filter_upwards [hh y hy] with n hn
    rw [← factor_increment hc hg hy (ha n).2.1 hn.2.le]
    exact abs_integral_le_integral_abs.trans
      (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => abs_nonneg _) hi.abs)

end
end LSV.Interval
