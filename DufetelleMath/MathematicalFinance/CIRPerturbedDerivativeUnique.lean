/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCurriedFormAt
import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorEquation
import DufetelleMath.MathematicalFinance.CIRCorrectionProfileSmall

/-! Identification of the dual derivative of the total state from the positive ratio. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]
local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "U" => (Θ × ℝ → ℝ)
local notation "R" => (ℝ → ℝ)
variable {s : ℕ}
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)] in
private theorem score_unique {f q q' : R} {L L' : B} (hf : ∀ x, 0 < f x)
    (h : ∀ᵐ z ∂μ, L z = cirPriceBandScore 0 z.1 - q z.1 ∧ deriv f z.1 = -L z * f z.1)
    (h' : ∀ᵐ z ∂μ, L' z = cirPriceBandScore 0 z.1 - q' z.1 ∧ deriv f z.1 = -L' z * f z.1) :
    L = L' ∧ ∀ᵐ z ∂μ, q z.1 = q' z.1 := by
  have he : ∀ᵐ z ∂μ, L z = L' z := (h.and h').mono fun z hz =>
    neg_injective (mul_right_cancel₀ (hf _).ne' (hz.1.2.symm.trans hz.2.2))
  refine ⟨Lp.ext he,((h.and h').and he).mono fun z hz => ?_⟩
  exact sub_right_injective (hz.1.1.1.symm.trans (hz.2.trans hz.1.2.1))

theorem IsCIRGeneratorEquationAt.derivative_unique {ξ : ℝ} {A C f d : R}
    {u : V} {du dv : V →L[ℝ] ℝ} (hf : ∀ x, 0 < f x)
    (h : IsCIRGeneratorEquationAt hν hr ξ A C f d u du)
    (h' : IsCIRGeneratorEquationAt hν hr ξ A C f d u dv) : du = dv := by
  obtain ⟨_,_,q,a,b,c,L,r,hz,hd,he⟩ := h
  obtain ⟨_,_,q',a',b',c',L',r',hz',hd',he'⟩ := h'
  obtain ⟨hL,hq⟩ := score_unique (L := L) (L' := L') (q := q) (q' := q') hf
    (hz.mono fun _ hx => hx.2.2.2) (hz'.mono fun _ hx => hx.2.2.2)
  have ha : a = a' := Lp.ext ((hz.and hz').mono fun _ h => h.1.1.trans h.2.1.symm)
  have hb : b = b' := by
    refine Lp.ext (((hz.and hz').and hq).mono fun z h => ?_)
    rw [h.1.1.2.1,h.1.2.2.1,h.2]
  have hc : c = c' := Lp.ext ((hz.and hz').mono fun _ h => h.1.2.2.1.trans h.2.2.2.1.symm)
  have hr' : r = r' := Lp.ext ((hd.and hd').mono fun _ h =>
    mul_right_cancel₀ (hf _).ne' (h.1.symm.trans h.2))
  rw [ha,hb,hc,hL,hr'] at he
  exact add_right_cancel (he.trans he'.symm)

theorem IsCIRHorizontalCorrection.unique_of_score {a : ℝ} {q q' c : R}
    {w p : U} {m : Dir × Dir} {i : Θ} {u : V} {f g : H × H}
    (hq : ∀ᵐ z ∂μ, q z.1 = q' z.1)
    (h : IsCIRHorizontalCorrection 0 a q c w p m i u f)
    (k : IsCIRHorizontalCorrection 0 a q' c w p m i u g) : f = g := by
  unfold IsCIRHorizontalCorrection IsCIRJointCurrent at h k
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · refine ((h.and k).and hq).mono fun z hz => ?_
    rw [hz.1.1.1,hz.1.2.1,hz.2]
  · refine ((h.and k).and hq).mono fun z hz => ?_
    rw [hz.1.1.2,hz.1.2.2]
    simp only [hz.2]

theorem HasCIRSpatialCorrection.unique_of_score {hT : 0 ≤ T} {a ξ : ℝ}
    {q q' : R} {c : ℝ → ℝ → ℝ} {w p : U} {e : Param} {t : Θ} {u : V} {f g : H × H}
    (hq : ∀ᵐ z ∂μ, q z.1 = q' z.1)
    (h : HasCIRSpatialCorrection 0 hT a ξ q c w p e t u f)
    (k : HasCIRSpatialCorrection 0 hT a ξ q' c w p e t u g) : f = g := by
  obtain ⟨m,n,α,β,γ,hm,hα,hβ,hγ,rfl⟩ := h
  obtain ⟨m',n',α',β',γ',hm',hα',hβ',hγ',rfl⟩ := k
  obtain ⟨rfl,rfl⟩ := hm.unique hm'
  have hg : γ = γ' := Prod.ext (hγ.1.trans hγ'.1.symm) (Lp.ext (hγ.2.trans hγ'.2.symm))
  rw [hα.unique_of_score hq hα',hβ.unique_of_score hq hβ',hg]

/-- At one date the physical equation determines the dual derivative
independently of all score, flux and correction representatives. -/
theorem IsCIRPerturbedEquationAt.derivative_unique (hT : 0 < T)
    {a ξ : ℝ} {c : ℝ → ℝ → ℝ} {w p : U} {e : Param} {t : Θ} {f d : R}
    {u : V} {du dv : V →L[ℝ] ℝ} (hf : ∀ x, 0 < f x)
    (h : IsCIRPerturbedEquationAt hν hr hT a ξ c w p e t f d u du)
    (k : IsCIRPerturbedEquationAt hν hr hT a ξ c w p e t f d u dv) : du = dv := by
  obtain ⟨_,_,_,q,L,α,hL,hα,he⟩ := h
  obtain ⟨_,_,_,q',L',β,hL',hβ,he'⟩ := k
  obtain ⟨rfl,hq⟩ := score_unique hf hL hL'
  have ha := hα.unique_of_score hq hβ
  rw [ha] at he
  exact add_right_cancel (IsCIRGeneratorEquationAt.derivative_unique hν hr hf he he')

end DufetelleMath.MathematicalFinance
