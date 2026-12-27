/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceIntegration

/-!
# Weak differentiation on the whole line with integrable traces at infinity
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (SectionDerivative)
namespace Score

private theorem small {u : ℝ → ℝ} (hu : Integrable u) {ε : ℝ} (hε : 0 < ε)
    {J : Set ℝ} (hm : MeasurableSet J) (hJ : volume J = ∞) :
    ∃ x ∈ J, ‖u x‖ < ε := by
  by_contra! h
  have he : IntegrableOn (fun _ => ε) J := by
    refine hu.integrableOn.norm.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_of_nonneg hε.le]
    exact h x hx
  rw [integrableOn_const_iff] at he
  simp [hε.ne',hJ] at he

theorem integral_zero {g G : ℝ → ℝ} (h : SectionDerivative univ g G)
    (hi : Integrable g) (hj : Integrable G) : (∫ x, G x) = 0 := by
  obtain ⟨u,he,_,ha,hd⟩ := h.line
  have hu : Integrable u := hi.congr he.symm
  have hd' : deriv u =ᵐ[volume] G := hd.mono fun _ hx => hx.deriv
  rw [← integral_congr_ae hd']
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he' (n : ℕ) : 0 < e n := by unfold e; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a ha' h₁ using fun n => small hu (he' n) (measurableSet_Iio (a := -(n:ℝ))) volume_Iio
  choose b hb' h₂ using fun n => small hu (he' n) (measurableSet_Ioi (a := (n:ℝ))) volume_Ioi
  have hl : Tendsto a atTop atBot := tendsto_atBot_mono (fun n => (ha' n).le)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hr : Tendsto b atTop atTop := tendsto_atTop_mono (fun n => (hb' n).le)
    tendsto_natCast_atTop_atTop
  have hlim := intervalIntegral_tendsto_integral (hj.congr hd'.symm) hl hr
  apply tendsto_nhds_unique hlim
  have hh := ht.add ht
  rw [add_zero] at hh
  refine squeeze_zero_norm (fun n => ?_) hh
  rw [(ha (a n) (b n)).integral_deriv_eq_sub]
  exact (norm_sub_le _ _).trans (add_le_add (h₂ n).le (h₁ n).le)

open LSV.Interval (PriceDensity)
variable {T : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity T Q) {s : ℝ}

theorem density_integral (hs : s ∈ Ioc 0 T) {g : ℝ → ℝ} (hi : Integrable g (Q s : Measure ℝ)) :
    Integrable (fun x => q.q (s,x)*g x) ∧
    (∫ x, q.q (s,x)*g x) = ∫ x, g x ∂(Q s : Measure ℝ) := by
  have hm := (q.continuous _ hs).measurable.aemeasurable (μ := volume)
  have hn (x : ℝ) := (q.positive _ hs x).le
  rw [← q.law s hs,integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  rw [← q.law s hs,integral_withDensity_ofReal _ _ hm (ae_of_all _ hn)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] at hi ⊢
  exact ⟨hi,trivial⟩

theorem line_parts (hs : s ∈ Ioc 0 T) {g G f F : ℝ → ℝ}
    (hg : SectionDerivative univ (fun x => q.q (s,x)*g x) (fun x => q.q (s,x)*G x))
    (hf : SectionDerivative univ f F)
    (hi : Integrable (fun x => g x*f x) (Q s : Measure ℝ))
    (hj : Integrable (fun x => G x*f x) (Q s : Measure ℝ))
    (hk : Integrable (fun x => g x*F x) (Q s : Measure ℝ)) :
    (∫ x, g x*F x ∂(Q s : Measure ℝ)) = -(∫ x, G x*f x ∂(Q s : Measure ℝ)) := by
  have hd : SectionDerivative univ (fun x => q.q (s,x)*(g x*f x))
      (fun x => q.q (s,x)*(G x*f x + g x*F x)) := by
    refine (hg.mul hf).replace (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_) <;> ring
  obtain ⟨hl,he⟩ := density_integral q hs (hj.fun_add hk)
  rw [integral_zero hd (density_integral q hs hi).1 hl,integral_add hj hk] at he
  linarith

end Score
end
end LSV.Calibration.CIR
