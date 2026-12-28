/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedFactorTimeLeibniz
import DufetelleMath.MathematicalFinance.CIRTimeEnergyScalarMomentJet
import Foundations.Analysis.LeibnizTimeJet

/-! Local price jets of marked factor moments, with the original horizontal energy. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirSqrtFibrePriceGraphGroup cirSqrtFibrePriceGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T) (j : ℤ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "State" => (ℝ × ℝ)
local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "cl" => clampTimeInterval hT.le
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

local notation "G" => timeContinuousImageGraph hT.le S[0]

/-- The order on the state stops at s. The last derivative of the moment
uses the horizontal energy of that state. All constants are uniform in the band. -/
theorem exists_cirMarkedFactorLocalJet (s : ℕ) (b : ℕ → Θ → State → ℝ)
    (hm : ∀ k t, Measurable (b k t)) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k t z, ‖b k t z‖ ≤ C)
    (hc : ∀ k z, Continuous (fun t => b k t z))
    (hs : ∀ k ≤ s, ∀ t, ContDiffOn ℝ ∞ (b k t) Pos)
    (hd : ∀ k ≤ s, ∀ t x y, 0 < y → HasDerivAt (fun r => b k t (r,y)) (b (k+1) t (x,y)) x)
    (u : Fin (s+1) → G) {B : ℝ} (hB : 0 ≤ B) (hNorm : ∀ i, ‖u i‖ ≤ B)
    (hw : ∀ (i : Fin s) (test : cirInteriorTests), (X[test]).compLpL 2 τ (u i.succ).val.2 =
      (D[test]).compLpL 2 τ (u i.castSucc).val.2) :
    ∃ U : weightedScalarPriceTimeJet (continuous_cirPriceBandWeight (j : ℝ))
        (cirPriceBandWeight_pos (j : ℝ)) hT.le s,
      ‖U‖ ≤ max (2^s*(K*C*B)) ((s+2 : ℝ)*(2^(s+1)*(K*C*B))) ∧
      ∀ t, (U.val.1 t).val 0 = M (Mul[hm 0,hb 0,t] ((u 0).val.1 t)) := by
  let idx (i : ℕ) : Fin (s+1) := ⟨min i s, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let v (i : ℕ) := (u (idx i)).val.2
  have he (i k : ℕ) := exists_cirMarkedFactorTimePair hν hr hT.le j heavy
    (b k) (hm k) hC (hb k) (hc k) (u (idx i))
  let c (i k : ℕ) := (he i k).choose
  let w (i k : ℕ) := (he i k).choose_spec.choose
  let g (i k : ℕ) := (he i k).choose_spec.choose_spec.choose
  have ha (i k : ℕ) := (he i k).choose_spec.choose_spec.choose_spec
  let f (i k : ℕ) := if i ≤ s then w i k else g s k
  have hK := mul_nonneg (Real.sqrt_nonneg (1+1/ν)) hC
  have hn (i : ℕ) := mul_le_mul_of_nonneg_left (hNorm (idx i)) hK
  have hf (i k : ℕ) (_ : i+k ≤ s+1) : ‖f i k‖ ≤ K*C*B := by
    by_cases h : i ≤ s
    · rw [show f i k = w i k from ite_eq_left h]
      exact (ha i k).2.1.trans (hn i)
    · rw [show f i k = g s k from ite_eq_right h]
      exact (ha s k).2.2.1.trans (hn s)
  have htrace (i k : ℕ) (h : i+k ≤ s) :
      (fun t => c i k (cl t)) =ᵐ[τ] f i k := by
    rw [show f i k = w i k from ite_eq_left ((Nat.le_add_right _ _).trans h)]
    exact (ha i k).2.2.2.2.1
  have hw' (i : ℕ) (hi : i < s) (test : cirInteriorTests) :
      (X[test]).compLpL 2 τ (v (i+1)) = (D[test]).compLpL 2 τ (v i) := by
    let l : Fin s := ⟨i,hi⟩
    have h₁ : idx (i+1) = l.succ := Fin.ext (min_eq_left hi)
    have h₀ : idx i = l.castSucc := Fin.ext (min_eq_left hi.le)
    exact (congrArg (fun z => (X[test]).compLpL 2 τ (u z).val.2) h₁).trans
      ((hw l test).trans (congrArg (fun z => (D[test]).compLpL 2 τ (u z).val.2) h₀.symm))
  have hl := cirMarkedFactorTimeLeibniz_ae hν hr hT.le j heavy s b hm hb hs hd v hw' f
    (fun i k hi => by
      rw [show f i k = w i k from ite_eq_left hi]
      exact (ha i k).2.2.2.2.2.mono fun _ h => h.1)
    (fun k => by
      rw [show f (s+1) k = g s k from ite_eq_right (Nat.not_succ_le_self s)]
      exact (ha s k).2.2.2.2.2.mono fun _ h => h.2)
  have hu := exists_weightedScalarPriceTimeJet_of_leibniz (continuous_cirPriceBandWeight (j : ℝ))
    (cirPriceBandWeight_pos (j : ℝ)) hT s c f (mul_nonneg hK hB)
    (fun i k _ => (ha i k).1.trans (hn i)) hf htrace hl
  refine hu.elim fun U hU => ⟨U,hU.1,fun t => (hU.2 t).trans ?_⟩
  have hz : idx 0 = 0 := Fin.ext (min_eq_left (Nat.zero_le _))
  exact ((ha 0 0).2.2.2.1 t).trans
    (congrArg (fun i => M (Mul[hm 0,hb 0,t] ((u i).val.1 t))) hz)

end DufetelleMath.MathematicalFinance
