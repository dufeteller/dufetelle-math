/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedFactorTimePair

/-! The top horizontal coordinate closes the Leibniz relations in square time. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirSqrtFibrePriceGraphGroup cirSqrtFibrePriceGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (j : ℤ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "State" => (ℝ × ℝ)
local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "cl" => clampTimeInterval hT
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "W" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))) : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "M" => cirPivotFactorPairing hν hr (j : ℝ) heavy (cirGammaFactorMoment_memLp hν hr).1
local notation "N" => cirPivotFactorPairing hν hr (j : ℝ) heavy (cirGammaFactorMoment_memLp hν hr).2
local notation "K" => Real.sqrt (1+1/ν)
local notation "Mul[" hm "," hb "," t "]" =>
  (boundedRealLpMultiplier (Measurable.aestronglyMeasurable ((hm) t)) (ae_of_all _ ((hb) t)) : H →L[ℝ] H)

local notation "X[" test "]" => cirPriceValueTest (zero_lt_one.trans hν) hr (j : ℝ) heavy test
local notation "D[" test "]" => cirPriceWeakDerivativeTest (zero_lt_one.trans hν) hr (j : ℝ) heavy test
local notation "Pos" => {z : State | 0 < z.2}

theorem cirMarkedFactorTimeLeibniz_ae (s : ℕ) (b : ℕ → Θ → State → ℝ)
    (hm : ∀ k t, Measurable (b k t)) {C : ℝ} (hb : ∀ k t z, ‖b k t z‖ ≤ C)
    (hs : ∀ k ≤ s, ∀ t, ContDiffOn ℝ ∞ (b k t) Pos)
    (hd : ∀ k ≤ s, ∀ t x y, 0 < y → HasDerivAt (fun r => b k t (r,y)) (b (k+1) t (x,y)) x)
    (u : ℕ → Lp V 2 τ)
    (hw : ∀ i < s, ∀ test : cirInteriorTests, (X[test]).compLpL 2 τ (u (i+1)) =
      (D[test]).compLpL 2 τ (u i))
    (f : ℕ → ℕ → Lp W 2 τ)
    (hf : ∀ i k, i ≤ s → ∀ᵐ t ∂τ, f i k t = M (Mul[hm k,hb k,cl t] (S[0] (u i t))))
    (hg : ∀ k, ∀ᵐ t ∂τ, f (s+1) k t = N (Mul[hm k,hb k,cl t] (S[1] (u s t)))) :
    ∀ᵐ t ∂τ, ∀ i k, i+k ≤ s → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, (f (i+1) k t + f i (k+1) t : W) x*φ x) = -(∫ x, f i k t x*deriv φ x) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
  by_cases hik : i+k ≤ s
  · have hi : i ≤ s := (Nat.le_add_right _ _).trans hik
    have hk : k ≤ s := (Nat.le_add_left _ _).trans hik
    have ht : ∀ᵐ t ∂τ, f (i+1) k t = N (Mul[hm k,hb k,cl t] (S[1] (u i t))) := by
      rcases hi.eq_or_lt with he|hl
      · subst i
        exact hg k
      · have ht := cirBochnerPriceWeakTests_joint_ae hν hr (j : ℝ) heavy (u i) (u (i+1)) (hw i hl)
        refine ((hf (i+1) k hl).and ht).mono fun t h => ?_
        exact h.1.trans (cirMarkedFactorMoment_horizontal_eq_of_weakTests hν hr j heavy
          (hm k (cl t)).aestronglyMeasurable (ae_of_all _ (hb k (cl t))) (u i t) (u (i+1) t) h.2).symm
    refine (ht.and ((hf i (k+1) hi).and (hf i k hi))).mono fun t Ht _ φ hφ hφC => ?_
    rw [Ht.1,Ht.2.1,Ht.2.2]
    exact cirMarkedFactorMoment_price_weak hν hr j heavy _ _ (hs k hk (cl t)) (hd k hk (cl t))
      (hm k (cl t)).aestronglyMeasurable (hm (k+1) (cl t)).aestronglyMeasurable
      (ae_of_all _ (hb k (cl t))) (ae_of_all _ (hb (k+1) (cl t))) (u i t) hφ hφC
  · exact ae_of_all _ fun _ h => (hik h).elim

end DufetelleMath.MathematicalFinance
