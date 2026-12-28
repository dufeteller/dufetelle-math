/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.GaussianTransportDirectionalScores
import DufetelleMath.MathematicalFinance.RelativeProductScores
import DufetelleMath.MathematicalFinance.SmoothGaussianFixingPrice

/-! Borel price estimates from common score envelopes on the sampling space. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability DufetelleMath.Analysis

/-- Uniform Borel price bounds allow a different measurable
background for each control line, independent of the same reserves. -/
theorem abs_smooth_gaussian_fixing_price_taylor_on_segment_with_background_family
    {Ω E K : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : K → Ω → E) (Z : Ω → Fin n → ℝ)
    (hξ : ∀ k, Measurable (ξ k)) (hZ : Measurable Z) (hInd : ∀ k, IndepFun (ξ k) Z μ)
    (hLaw : μ.map Z = Measure.pi (fun _ => gaussianReal 0 1))
    (F : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ ≃o ℝ)
    (J : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
    (hF : ∀ k t e j x z, HasDerivAt (F k t e j x) (J k t e j x z) z)
    (hJ : ∀ k t e j x z, 0 < J k t e j x z)
    (hm : ∀ k j, Measurable (fun z : (ℝ × E × (Fin j → ℝ)) × ℝ =>
      F k z.1.1 z.1.2.1 j z.1.2.2 z.2))
    (hC : ∀ k e j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => F k z.1 e j x z.2))
    (density : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) × ℝ → ℝ)
    (hDensity : ∀ k t e j x y, density k t e j (x,y) =
      gaussianTransportDensity ((F k t e j x).symm y) (J k t e j x ((F k t e j x).symm y)))
    (d₂ d₄ : K × ↥(Icc (0 : ℝ) 1) → Ω → ℝ) (S Q : Fin n → K × ↥(Icc (0 : ℝ) 1) → Ω → ℝ)
    (hS₂ : ∀ i, UniformFiniteMomentEnvelope μ d₂ (S i))
    (hS₄ : ∀ i, UniformFiniteMomentEnvelope μ d₄ (S i))
    (hQ : ∀ i, UniformFiniteMomentEnvelope μ (d₄*d₄) (Q i))
    (hd₂ : ∀ k, MemLp (d₂ k) 2 μ) (hd₄ : ∀ k, MemLp (d₄ k) 4 μ)
    (κ : K → ℝ) {C₂ C₄ : ℝ} (hC₂ : 0 ≤ C₂)
    (h₂ : ∀ x : K × ↥(Icc (0 : ℝ) 1), lpNorm (d₂ x) 2 μ ≤ C₂*κ x.1)
    (h₄ : ∀ x : K × ↥(Icc (0 : ℝ) 1), lpNorm (d₄ x) 4 μ ≤ C₄*κ x.1)
    {payoff : E × (Fin n → ℝ) → ℝ} (hPay : Measurable payoff) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B) :
    let Y := fun k t w => (ξ k w,gaussianTerminalFixings (F k t (ξ k w)) n (Z w))
    let cell := fun k (i : Fin n) t (x : E × (Fin n → ℝ)) =>
      density k t x.1 i.val (fun j => x.2 ⟨j.val,j.isLt.trans i.isLt⟩,x.2 i)
    let t₀ : Icc (0 : ℝ) 1 := ⟨0,le_rfl,by norm_num⟩
    (∀ k (t : Icc (0 : ℝ) 1), ∀ᵐ w ∂μ, ∀ i,
      let p := fun v => cell k i v (Y k t w)
      S i (k,t) w = deriv p t/p t ∧ Q i (k,t) w = deriv (deriv p) t/p t) →
    ∃ P₁ ≥ 0, ∃ P₂ ≥ 0, ∀ k,
      Integrable (fun w => ∑ i,S i (k,t₀) w) μ ∧
      (∫ w,|∑ i,S i (k,t₀) w| ∂μ) ≤ P₁*κ k ∧
      |(∫ w,payoff (Y k 1 w) ∂μ)-(∫ w,payoff (Y k 0 w) ∂μ)-
        (∫ w,payoff (Y k 0 w)*(∑ i,S i (k,t₀) w) ∂μ)| ≤ B*P₂*(κ k)^2/2 := by
  intro Y cell t₀ hScore
  obtain ⟨P₁,hP₁,P₂,hP₂,hBudget⟩ := gaussian_grid_score_uniform_L1_bounds d₂ d₄ S Q
    hS₂ hS₄ hQ hd₂ hd₄ (κ ∘ Prod.fst) hC₂ h₂ h₄
  refine ⟨P₁,hP₁,P₂,hP₂,fun k => ?_⟩
  let ν := (μ.map (ξ k)).prod (volume : Measure (Fin n → ℝ))
  let p := fun t x => ∏ i,cell k i t x
  have hD := smooth_gaussian_fixing_grid_density μ n (ξ k) Z (hξ k) hZ (hInd k) hLaw (F k) (J k)
    (hF k) (hJ k) (hm k) (hC k) (density k) (hDensity k)
  change Measurable (Function.uncurry p) ∧ (∀ t x, 0 < p t x) ∧
    (∀ x, ContDiff ℝ 2 (fun t => p t x)) ∧ (∀ t, Measurable (Y k t)) ∧
    (∀ t, μ.map (Y k t) = ν.withDensity (fun x => ENNReal.ofReal (p t x))) at hD
  obtain ⟨hDm,hDp,hDc,hY,hLaw'⟩ := hD
  let Ssum := fun (t : Icc (0 : ℝ) 1) w => ∑ i,S i (k,t) w
  let Qsum := fun (t : Icc (0 : ℝ) 1) w => (Ssum t w)^2+∑ i,(Q i (k,t) w-(S i (k,t) w)^2)
  have hSums (t : Icc (0 : ℝ) 1) : ∀ᵐ w ∂μ,
      Ssum t w = deriv (fun v => p v (Y k t w)) t/p t (Y k t w) ∧
      Qsum t w = deriv (deriv (fun v => p v (Y k t w))) t/p t (Y k t w) := by
    filter_upwards [hScore k t] with w hw
    let x := Y k t w
    have hPos (i : Fin n) (v : ℝ) : 0 < cell k i v x := by
      dsimp only [cell]
      rw [hDensity]
      exact div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (hJ ..)
    have hCellC (i : Fin n) : ContDiff ℝ 2 (fun v => cell k i v x) := by
      let seen := fun j : Fin i.val => x.2 ⟨j.val,j.isLt.trans i.isLt⟩
      have h := contDiff_gaussianTerminal_density_family (fun t => F k t x.1 i.val seen)
        (fun t => J k t x.1 i.val seen) (hC k x.1 i.val seen)
        (fun t => hF k t x.1 i.val seen) (fun t => hJ k t x.1 i.val seen)
      have he : (fun t : ℝ => cell k i t x) = fun t =>
          gaussianTransportDensity ((F k t x.1 i.val seen).symm (x.2 i))
            (J k t x.1 i.val seen ((F k t x.1 i.val seen).symm (x.2 i))) :=
        funext (fun t => hDensity k t x.1 i.val seen (x.2 i))
      have hLine : ContDiff ℝ 2 (fun t : ℝ => (t,x.2 i)) :=
        contDiff_id.prodMk (contDiff_const (c := x.2 i))
      have hComp := h.comp hLine
      change ContDiff ℝ 2 (fun t : ℝ =>
        gaussianTransportDensity ((F k t x.1 i.val seen).symm (x.2 i))
          (J k t x.1 i.val seen ((F k t x.1 i.val seen).symm (x.2 i)))) at hComp
      rw [he]
      exact hComp
    have h := product_relative_deriv_ratios (fun i v => cell k i v x) hPos hCellC t
    have hs (i : Fin n) := (hw i).1
    have hq (i : Fin n) := (hw i).2
    change Ssum t w = _ ∧ Qsum t w = _
    exact ⟨by dsimp only [Ssum]; simp_rw [hs]; exact h.1.symm,
      by dsimp only [Qsum,Ssum]; simp_rw [hs,hq]; exact h.2.symm⟩
  have hSfun (t : Icc (0 : ℝ) 1) : (∑ i,S i) (k,t) = Ssum t := by
    funext w
    simp only [Finset.sum_apply,Ssum]
  have hQfun (t : Icc (0 : ℝ) 1) :
      (((∑ i,S i)*(∑ i,S i)) + ∑ i,(Q i-S i*S i)) (k,t) = Qsum t := by
    funext w
    simp only [Finset.sum_apply,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Qsum,Ssum,pow_two]
  have hS₀ : Integrable (Ssum t₀) μ ∧ (∫ w,|Ssum t₀ w| ∂μ) ≤ P₁*κ k := by
    have h := (hBudget (k,t₀)).1
    change Integrable ((∑ i,S i) (k,t₀)) μ ∧ (∫ w,|(∑ i,S i) (k,t₀) w| ∂μ) ≤ P₁*κ k at h
    rwa [hSfun] at h
  have hQ₀ (t : Icc (0 : ℝ) 1) : Integrable (Qsum t) μ ∧ (∫ w,|Qsum t w| ∂μ) ≤ P₂*(κ k)^2 := by
    have h := (hBudget (k,t)).2
    let allQ := ((∑ i,S i)*(∑ i,S i)) + ∑ i,(Q i-S i*S i)
    change Integrable (allQ (k,t)) μ ∧ (∫ w,|allQ (k,t) w| ∂μ) ≤ P₂*(κ k)^2 at h
    have he : allQ (k,t) = Qsum t := hQfun t
    rwa [he] at h
  refine ⟨hS₀.1,hS₀.2,?_⟩
  have h := abs_borel_price_taylor_of_pullback_density_scores μ ν (Y k) hY p hDm hDp hDc hLaw'
    hPay hB₀ hB (M := P₂*(κ k)^2)
    (hS₀.1.congr ((hSums t₀).mono (fun _ h => h.1))) (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with t ht
      let t' : Icc (0 : ℝ) 1 := ⟨t,ht.1.le,ht.2⟩
      obtain ⟨hI,hBnd⟩ := hQ₀ t'
      have hEq := (hSums t').mono fun _ h => h.2
      exact ⟨hI.congr hEq,(integral_congr_ae (hEq.mono (fun _ h => congrArg abs h))).symm.trans_le hBnd⟩)
  have he := integral_congr_ae ((hSums t₀).mono (fun w hw => congrArg (fun z => payoff (Y k 0 w)*z) hw.1))
  rw [← he] at h
  simpa only [Ssum,mul_assoc] using h

/-- Uniform envelopes on the sampling space give uniform Borel price
bounds for Gaussian fixing transports over a family of control lines. -/
theorem abs_smooth_gaussian_fixing_price_taylor_on_segment_of_uniform_pulled_scores
    {Ω E K : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : Ω → E) (Z : Ω → Fin n → ℝ)
    (hξ : Measurable ξ) (hZ : Measurable Z) (hInd : IndepFun ξ Z μ)
    (hLaw : μ.map Z = Measure.pi (fun _ => gaussianReal 0 1))
    (F : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ ≃o ℝ)
    (J : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
    (hF : ∀ k t e j x z, HasDerivAt (F k t e j x) (J k t e j x z) z)
    (hJ : ∀ k t e j x z, 0 < J k t e j x z)
    (hm : ∀ k j, Measurable (fun z : (ℝ × E × (Fin j → ℝ)) × ℝ =>
      F k z.1.1 z.1.2.1 j z.1.2.2 z.2))
    (hC : ∀ k e j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => F k z.1 e j x z.2))
    (density : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) × ℝ → ℝ)
    (hDensity : ∀ k t e j x y, density k t e j (x,y) =
      gaussianTransportDensity ((F k t e j x).symm y) (J k t e j x ((F k t e j x).symm y)))
    (d₂ d₄ : K × ↥(Icc (0 : ℝ) 1) → Ω → ℝ) (S Q : Fin n → K × ↥(Icc (0 : ℝ) 1) → Ω → ℝ)
    (hS₂ : ∀ i, UniformFiniteMomentEnvelope μ d₂ (S i))
    (hS₄ : ∀ i, UniformFiniteMomentEnvelope μ d₄ (S i))
    (hQ : ∀ i, UniformFiniteMomentEnvelope μ (d₄*d₄) (Q i))
    (hd₂ : ∀ k, MemLp (d₂ k) 2 μ) (hd₄ : ∀ k, MemLp (d₄ k) 4 μ)
    (κ : K → ℝ) {C₂ C₄ : ℝ} (hC₂ : 0 ≤ C₂)
    (h₂ : ∀ x : K × ↥(Icc (0 : ℝ) 1), lpNorm (d₂ x) 2 μ ≤ C₂*κ x.1)
    (h₄ : ∀ x : K × ↥(Icc (0 : ℝ) 1), lpNorm (d₄ x) 4 μ ≤ C₄*κ x.1)
    {payoff : E × (Fin n → ℝ) → ℝ} (hPay : Measurable payoff) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B) :
    let Y := fun k t w => (ξ w,gaussianTerminalFixings (F k t (ξ w)) n (Z w))
    let cell := fun k (i : Fin n) t (x : E × (Fin n → ℝ)) =>
      density k t x.1 i.val (fun j => x.2 ⟨j.val,j.isLt.trans i.isLt⟩,x.2 i)
    let t₀ : Icc (0 : ℝ) 1 := ⟨0,le_rfl,by norm_num⟩
    (∀ k (t : Icc (0 : ℝ) 1), ∀ᵐ w ∂μ, ∀ i,
      let p := fun v => cell k i v (Y k t w)
      S i (k,t) w = deriv p t/p t ∧ Q i (k,t) w = deriv (deriv p) t/p t) →
    ∃ P₁ ≥ 0, ∃ P₂ ≥ 0, ∀ k,
      Integrable (fun w => ∑ i,S i (k,t₀) w) μ ∧
      (∫ w,|∑ i,S i (k,t₀) w| ∂μ) ≤ P₁*κ k ∧
      |(∫ w,payoff (Y k 1 w) ∂μ)-(∫ w,payoff (Y k 0 w) ∂μ)-
        (∫ w,payoff (Y k 0 w)*(∑ i,S i (k,t₀) w) ∂μ)| ≤ B*P₂*(κ k)^2/2 := by
  exact abs_smooth_gaussian_fixing_price_taylor_on_segment_with_background_family
    μ n (fun _ => ξ) Z (fun _ => hξ) hZ (fun _ => hInd) hLaw F J hF hJ hm hC density hDensity
    d₂ d₄ S Q hS₂ hS₄ hQ hd₂ hd₄ κ hC₂ h₂ h₄ hPay hB₀ hB

/-- Uniform envelopes on the sampling space give uniform Borel price
bounds for Gaussian fixing transports over a family of control lines. -/
theorem abs_smooth_gaussian_fixing_price_taylor_of_uniform_pulled_scores
    {Ω E K : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : Ω → E) (Z : Ω → Fin n → ℝ)
    (hξ : Measurable ξ) (hZ : Measurable Z) (hInd : IndepFun ξ Z μ)
    (hLaw : μ.map Z = Measure.pi (fun _ => gaussianReal 0 1))
    (F : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ ≃o ℝ)
    (J : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
    (hF : ∀ k t e j x z, HasDerivAt (F k t e j x) (J k t e j x z) z)
    (hJ : ∀ k t e j x z, 0 < J k t e j x z)
    (hm : ∀ k j, Measurable (fun z : (ℝ × E × (Fin j → ℝ)) × ℝ =>
      F k z.1.1 z.1.2.1 j z.1.2.2 z.2))
    (hC : ∀ k e j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => F k z.1 e j x z.2))
    (density : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) × ℝ → ℝ)
    (hDensity : ∀ k t e j x y, density k t e j (x,y) =
      gaussianTransportDensity ((F k t e j x).symm y) (J k t e j x ((F k t e j x).symm y)))
    (d₂ d₄ : K × ℝ → Ω → ℝ) (S Q : Fin n → K × ℝ → Ω → ℝ)
    (hS₂ : ∀ i, UniformFiniteMomentEnvelope μ d₂ (S i))
    (hS₄ : ∀ i, UniformFiniteMomentEnvelope μ d₄ (S i))
    (hQ : ∀ i, UniformFiniteMomentEnvelope μ (d₄*d₄) (Q i))
    (hd₂ : ∀ k, MemLp (d₂ k) 2 μ) (hd₄ : ∀ k, MemLp (d₄ k) 4 μ)
    (κ : K → ℝ) {C₂ C₄ : ℝ} (hC₂ : 0 ≤ C₂)
    (h₂ : ∀ x : K × ℝ, lpNorm (d₂ x) 2 μ ≤ C₂*κ x.1)
    (h₄ : ∀ x : K × ℝ, lpNorm (d₄ x) 4 μ ≤ C₄*κ x.1)
    {payoff : E × (Fin n → ℝ) → ℝ} (hPay : Measurable payoff) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B) :
    let Y := fun k t w => (ξ w,gaussianTerminalFixings (F k t (ξ w)) n (Z w))
    let cell := fun k (i : Fin n) t (x : E × (Fin n → ℝ)) =>
      density k t x.1 i.val (fun j => x.2 ⟨j.val,j.isLt.trans i.isLt⟩,x.2 i)
    (∀ k t, ∀ᵐ w ∂μ, ∀ i,
      let p := fun v => cell k i v (Y k t w)
      S i (k,t) w = deriv p t/p t ∧ Q i (k,t) w = deriv (deriv p) t/p t) →
    ∃ P₁ ≥ 0, ∃ P₂ ≥ 0, ∀ k,
      Integrable (fun w => ∑ i,S i (k,0) w) μ ∧
      (∫ w,|∑ i,S i (k,0) w| ∂μ) ≤ P₁*κ k ∧
      |(∫ w,payoff (Y k 1 w) ∂μ)-(∫ w,payoff (Y k 0 w) ∂μ)-
        (∫ w,payoff (Y k 0 w)*(∑ i,S i (k,0) w) ∂μ)| ≤ B*P₂*(κ k)^2/2 := by
  intro Y cell hScore
  let I := Icc (0 : ℝ) 1
  let index := fun z : K × I => (z.1,z.2.val)
  have h := abs_smooth_gaussian_fixing_price_taylor_on_segment_of_uniform_pulled_scores
    μ n ξ Z hξ hZ hInd hLaw F J hF hJ hm hC density hDensity
    (d₂ ∘ index) (d₄ ∘ index) (fun i => S i ∘ index) (fun i => Q i ∘ index)
    (fun i => (hS₂ i).comp_index index) (fun i => (hS₄ i).comp_index index)
    (fun i => (hQ i).comp_index index) (fun x => hd₂ (index x)) (fun x => hd₄ (index x))
    κ hC₂ (fun x => h₂ (index x)) (fun x => h₄ (index x)) hPay hB₀ hB
    (fun k t => hScore k t.val)
  exact h

end DufetelleMath.MathematicalFinance
