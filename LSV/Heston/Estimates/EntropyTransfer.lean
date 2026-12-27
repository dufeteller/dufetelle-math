/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.ActualUniformEntropyFromBudgets
import LSV.Classical.ActualUniformSourceBudget
import LSV.Classical.WeakEntropyCoercivity
import LSV.Classical.ScalarJHolderBound
import LSV.WeightedHolderBudgets
import Mathlib.Tactic

/-! Transfer of entropy estimates to the selected periodic approximation family. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV.HestonPreparation
noncomputable section

-- h is chosen below ν; k is its conjugate, with no bound on k.
theorem holder_exponent_pair (h : ℝ) (hh : 1 < h) :
    h.HolderConjugate (h/(h-1)) := by
  have hd : 0 < h-1 := by linarith
  refine Real.holderConjugate_iff.mpr ⟨hh, ?_⟩
  field_simp [hd.ne', (show h ≠ 0 by linarith)] <;> ring

-- Choose beta*B strictly below ν, even when ν is arbitrarily close to 1.
theorem admissible_inverse_holder (ν β : ℝ) (hβ : 1 ≤ β) (hν : β < ν) :
    let B := (1+ν/β)/2
    1 < B ∧ β*B < ν ∧ 1 < B/(B-1) := by
  dsimp only
  have hb : 0 < β := by linarith
  have h : 1 < ν/β := (lt_div_iff₀ hb).2 (by simpa using hν)
  have he : β*((1+ν/β)/2)=(β+ν)/2 := by
    field_simp [hb.ne'] <;> ring
  refine ⟨by linarith, by rw [he]; linarith, ?_⟩
  apply (lt_div_iff₀ (by linarith : 0 < (1+ν/β)/2-1)).2
  simp

-- The high score moment is harmless; it is a scalar score, not a CIR moment.
theorem score_weight_power_bound (s k : ℝ) (hk : 0 ≤ k) :
    (1+s^2)^k ≤ (2:ℝ)^k*(1+|s|^(2*k)) := by
  have hs : 0 ≤ |s| := abs_nonneg s
  by_cases h : |s| ≤ 1
  · have hs2 : s^2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using (sq_le_sq₀ hs zero_le_one).2 h
    have hb := Real.rpow_le_rpow (show 0 ≤ 1+s^2 by positivity)
      (show 1+s^2 ≤ 2 by linarith) hk
    exact hb.trans (le_mul_of_one_le_right (Real.rpow_nonneg (by norm_num) _)
      (by linarith [Real.rpow_nonneg hs (2*k)]))
  · have hs2 : 1 ≤ s^2 := by
      simpa only [one_pow, sq_abs] using (sq_le_sq₀ zero_le_one hs).2 (le_of_not_ge h)
    have hb := Real.rpow_le_rpow (show 0 ≤ 1+s^2 by positivity)
      (show 1+s^2 ≤ 2*s^2 by linarith) hk
    calc
      _ ≤ (2*s^2)^k := hb
      _ = (2:ℝ)^k*|s|^(2*k) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg s), Real.rpow_mul hs,
          Real.rpow_two, sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) _)

-- Replace the G0 Cauchy--Schwarz step (K²) with arbitrary conjugate exponents.
theorem scalar_J_holder_admissible {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (q K s : Ω → ℝ) (h k : ℝ) (hhk : h.HolderConjugate k)
    (hq : Measurable q) (hK : Measurable K) (hs : Measurable s)
    (hq0 : ∀ᵐ x ∂μ, 0 ≤ q x) (hK0 : ∀ᵐ x ∂μ, 0 ≤ K x)
    (hiq : Integrable q μ) (hmass : ∫ x,q x ∂μ=1)
    (hiK : Integrable (fun x=>q x*(K x)^h) μ)
    (his : Integrable (fun x=>q x*|s x|^(2*k)) μ) :
    Integrable (fun x=>q x*(K x*(1+(s x)^2))) μ ∧
    (∫ x,q x*(K x*(1+(s x)^2)) ∂μ) ≤
      (∫ x,q x*(K x)^h ∂μ)^(1/h)*
        ((2:ℝ)^k*(1+∫ x,q x*|s x|^(2*k) ∂μ))^(1/k) := by
  let H := fun x => 1+(s x)^2
  have hHm : Measurable H := measurable_const.add (hs.pow_const 2)
  have hH0 : ∀ᵐ x ∂μ, 0 ≤ H x := ae_of_all _ (fun x => by dsimp [H]; positivity)
  have hk : 0 < k := hhk.symm.pos
  have hd : ∀ᵐ x ∂μ, ‖q x*(H x)^k‖ ≤ (2:ℝ)^k*(q x+q x*|s x|^(2*k)) := by
    filter_upwards [hq0,hH0] with x hx hHx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx (Real.rpow_nonneg hHx _))]
    calc
      _ ≤ q x * ((2 : ℝ)^k * (1 + |s x|^(2*k))) :=
        mul_le_mul_of_nonneg_left (score_weight_power_bound (s x) k hk.le) hx
      _ = _ := by ring
  have hp : Continuous (fun x : ℝ => (1+x^2)^k) :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const (fun _ => Or.inr hk.le)
  have hiH : Integrable (fun x=>q x*(H x)^k) μ :=
    ((hiq.add his).const_mul ((2:ℝ)^k)).mono'
      (hq.mul (hp.measurable.comp hs)).aestronglyMeasurable hd
  have hbH : (∫ x,q x*(H x)^k ∂μ) ≤ (2:ℝ)^k*(1+∫ x,q x*|s x|^(2*k) ∂μ) := by
    have hb := integral_mono_ae hiH ((hiq.add his).const_mul ((2:ℝ)^k))
      (hd.mono (fun x hx=>(le_abs_self _).trans (by simpa only [Real.norm_eq_abs,Pi.add_apply] using hx)))
    simpa only [Pi.add_apply,integral_const_mul,integral_add hiq his,hmass] using hb
  have hb := weighted_holder_integral_bound q K H h k hhk hq hK hHm hq0 hK0 hH0 hiK hiH
  refine ⟨hb.1,hb.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (integral_nonneg_of_ae ((hq0.and hH0).mono (fun x hx=>mul_nonneg hx.1 (Real.rpow_nonneg hx.2 _))))
    hbH (by positivity))
    (Real.rpow_nonneg (integral_nonneg_of_ae ((hq0.and hK0).mono
      (fun x hx=>mul_nonneg hx.1 (Real.rpow_nonneg hx.2 _)))) _)

-- This is the actual source: H and Hx are only integrated, never pointwise bounded.
theorem actual_integrated_source_budget
    {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)
    (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (s RH RJ RX : ℝ) (hs : 0<s) (hsT : s<g.T)
    (hH : (∫ t in s..g.T,S.limitEntropyHSource L t) ≤ RH)
    (hJ : (∫ t in s..g.T,S.limitEntropyJSource L t) ≤ RJ)
    (hX : (∫ t in s..g.T,S.limitEntropyHxSource L t) ≤ RX) :
    (∫ t in s..g.T,|S.limitEntropySource L t|) ≤
      (2*RH+RJ/2+RX/2)/(1-g.rhoStar) := by
  have hHi := active_time_intervalIntegrable
    ((S.actual_entropyH_source_time_L1 hg L).1.restrict (s:=Ioc 0 g.T)) s g.T hs hsT.le le_rfl
  have hJi := active_time_intervalIntegrable (S.actual_entropyJ_source_time_L1 hg L).1 s g.T hs hsT.le le_rfl
  have hXi := active_time_intervalIntegrable (S.actual_entropyHx_source_time_L1 hg L).1 s g.T hs hsT.le le_rfl
  have hsub : Icc s g.T ⊆ Ioc 0 g.T := fun t ht=>⟨hs.trans_le ht.1,ht.2⟩
  have hpos := ae_restrict_of_ae_restrict_of_subset hsub (S.actual_entropy_sources_nonnegative hg L)
  have he : (∫ t in s..g.T,|S.limitEntropySource L t|) =
      ∫ t in s..g.T,S.limitEntropySource L t := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hsT.le]
    have hpos' := ae_restrict_of_ae_restrict_of_subset
      (show Ioc s g.T ⊆ Icc s g.T from fun _ ht => ⟨ht.1.le, ht.2⟩) hpos
    filter_upwards [hpos'] with t ht
    exact abs_of_nonneg ht.2.2.2
  rw [he]
  simp only [ClassicalSelectedFiniteDensitySequence.limitEntropySource]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add ((hHi.const_mul 2).add (hJi.div_const 2)) (hXi.div_const 2),
    intervalIntegral.integral_add (hHi.const_mul 2) (hJi.div_const 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_div,intervalIntegral.integral_div]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith [g.rhoStar_lt_one])

-- Direct application of the existing BV wrapper to the actual same r.
theorem actual_energy_from_integrated_budgets
    {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
    {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)
    (hg : g.SmoothFactorTimeProfile) (δ C Q R : ℝ)
    (hδ : 0 < δ) (hδT : δ < g.T) (hQ : 0 < Q) (hLy : 1≤g.initial.Ly)
    (hlower : ∀ᵐ t ∂volume.restrict (Ioo 0 g.T), -C ≤ S.limitConditionalEntropy L t)
    (hM : ∀ᵐ t ∂activeTimeMeasure g.T,r.weakInverseFactorMoment t≤Q)
    (hsource : (∫ t in (δ/2)..g.T,|S.limitEntropySource L t|)≤R) :
    (∫ t in δ..g.T,r.timeEnergy t) ≤
      (2*R+max (Real.log 2)
        (-1/2*Real.log (2*(((1-g.rhoStar)/8)/(4*Q))*(δ-δ/2)))+C)/((1-g.rhoStar)/8) := by
  have hsub : Icc (δ/2) δ ⊆ Ioc 0 g.T := fun t ht=>
    ⟨(show 0<δ/2 by positivity).trans_le ht.1,ht.2.trans hδT.le⟩
  have hc : ∀ᵐ t ∂volume.restrict (Icc (δ/2) δ),
      Real.log 2≤S.limitConditionalEntropy L t →
        Real.exp (2*S.limitConditionalEntropy L t)≤4*Q*r.timeEnergy t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hM,
      ae_restrict_of_ae_restrict_of_subset hsub (r.actual_weak_entropy_threshold_coercivity hg hLy)] with t hm ht
    exact ht Q hm
  obtain ⟨H,hterm,_,_,_,_,_,_,_,hE⟩ :=
    r.actual_uniform_entropy_energy_of_budgets hg δ C Q R hδ hδT hQ hlower hc hsource
  apply (le_div_iff₀ (by linarith [g.rhoStar_lt_one] : 0<(1-g.rhoStar)/8)).2
  simpa only [mul_comm] using hE

end
end LSV.HestonPreparation
