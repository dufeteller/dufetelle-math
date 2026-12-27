/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVariableGammaMomentTrace
import DufetelleMath.MathematicalFinance.CIRTimeEnergyScalarMomentJet

/-! A mixed scalar price jet for time-varying profiles of the original gamma law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirVariableScalarMomentGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirVariableScalarMomentSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "H" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) : Type)
local notation "A" => (Lp ℝ 2 γ : Type)
local notation "M" => cirVariableGammaMomentTime (T := T) hν hr j heavy

/-- Smoothly represented gamma profiles varying in time give a mixed scalar
jet. The final square-time coordinate uses its matched horizontal profile. -/
theorem exists_cirVariableGammaScalarMomentJet (hT : 0 < T) (s : ℕ)
    (a : C(Θ,A)) (b bx : Lp A ⊤ τ)
    (ha : (fun t => a (clampTimeInterval hT.le t)) =ᵐ[τ] b)
    (hSmooth : ∀ᵐ t ∂τ, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ b t =ᵐ[γ] ψ)
    (hMatch : ∀ᵐ t ∂τ, ∀ᵐ y ∂γ, bx t y*Real.sqrt (rate*y/ν) = b t y)
    (u : Fin (s+1) → timeContinuousImageGraph hT.le S)
    {B : ℝ} (hB : 0 ≤ B) (hNorm : ∀ k, ‖u k‖ ≤ B)
    (hWeak : ∀ (i : Fin s) (test : cirInteriorTests),
      (cirPriceValueTest ν₀ hr j heavy test).compLpL 2 τ (u i.succ).val.2 =
        (cirPriceWeakDerivativeTest ν₀ hr j heavy test).compLpL 2 τ (u i.castSucc).val.2) :
    ∃ U : weightedScalarPriceTimeJet (continuous_cirPriceBandWeight j) (cirPriceBandWeight_pos j) hT.le s,
      ‖U‖ ≤ max (‖a‖*B) ((s+2 : ℝ)*(max ‖b‖ ‖bx‖*B)) ∧
      (∀ t (k : Fin (s+1)), (U.val.1 t).val k = cirVariableGammaMomentTrace hν hr j heavy a (u k).val.1 t) ∧
      (∀ᵐ t ∂τ, (∀ k : Fin (s+1), (U.val.2 t).val k.castSucc = M 0 b (u k).val.2 t) ∧
        (U.val.2 t).val (Fin.last (s+1)) = M 1 bx (u (Fin.last s)).val.2 t) := by
  let c (k : Fin (s+1)) := cirVariableGammaMomentTrace hν hr j heavy a (u k).val.1
  let f₀ (k : Fin (s+1)) := M 0 b (u k).val.2
  let f₁ := M 1 bx (u (Fin.last s)).val.2
  let f : Fin (s+2) → Lp H 2 τ := Fin.lastCases f₁ f₀
  have fcast (k : Fin (s+1)) : f k.castSucc = f₀ k :=
    Fin.lastCases_castSucc (motive := fun _ => Lp H 2 τ) (last := f₁) (cast := f₀) k
  have flast : f (Fin.last (s+1)) = f₁ :=
    Fin.lastCases_last (motive := fun _ => Lp H 2 τ) (last := f₁) (cast := f₀)
  have hc (k : Fin (s+1)) : ‖c k‖ ≤ ‖a‖*B :=
    (norm_cirVariableGammaMomentTrace_le hν hr j heavy a (u k).val.1).trans
      (mul_le_mul_of_nonneg_left ((le_max_left _ _ : ‖(u k).val.1‖ ≤ ‖u k‖).trans (hNorm k)) (norm_nonneg _))
  have hsquare (k : Fin (s+1)) : ‖(u k).val.2‖ ≤ B :=
    (le_max_right _ _ : ‖(u k).val.2‖ ≤ ‖u k‖).trans (hNorm k)
  have hhigh : ‖f (Fin.last (s+1))‖ ≤ max ‖b‖ ‖bx‖*B := (congrArg norm flast).le.trans
    ((norm_cirVariableGammaMomentTime_le hν hr j heavy 1 bx (u (Fin.last s)).val.2).trans
      (mul_le_mul (le_max_right _ _) (hsquare _) (norm_nonneg _) ((norm_nonneg _).trans (le_max_right _ _))))
  have hlow (k : Fin (s+1)) : ‖f k.castSucc‖ ≤ max ‖b‖ ‖bx‖*B := (congrArg norm (fcast k)).le.trans
    ((norm_cirVariableGammaMomentTime_le hν hr j heavy 0 b (u k).val.2).trans
      (mul_le_mul (le_max_left _ _) (hsquare _) (norm_nonneg _) ((norm_nonneg _).trans (le_max_left _ _))))
  have hf : ∀ k : Fin (s+2), ‖f k‖ ≤ max ‖b‖ ‖bx‖*B := Fin.lastCases hhigh hlow
  have hf₀ (k : Fin (s+1)) : f k.castSucc =ᵐ[τ] f₀ k :=
    ae_of_all τ fun t => congrArg (fun z : Lp H 2 τ => z t) (fcast k)
  have hf₁ : f (Fin.last (s+1)) =ᵐ[τ] f₁ :=
    ae_of_all τ fun t => congrArg (fun z : Lp H 2 τ => z t) flast
  have hTrace (k : Fin (s+1)) : (fun t => c k (clampTimeInterval hT.le t)) =ᵐ[τ] f k.castSucc :=
    (cirVariableGammaMomentTrace_bochner_ae hν hr j heavy hT.le a b (u k) ha).trans (hf₀ k).symm
  have hStrong (t : Θ) (i : Fin s) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
      (∫ x, c i.succ t x*φ x) = -(∫ x, c i.castSucc t x*deriv φ x) :=
    cirVariableGammaMomentTrace_weakTest hν hr j heavy hT a b (u i.castSucc) (u i.succ) ha (hWeak i) hSmooth t
      ⟨φ,hφ,hφC⟩
  have hTests : ∀ᵐ t ∂τ, ∀ (k : Fin (s+1)) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f k.succ t x*φ x) = -(∫ x, f k.castSucc t x*deriv φ x) := by
    filter_upwards [ae_all_iff.2 hTrace,hf₀ (Fin.last s),hf₁,
      cirVariableGammaMomentTime_horizontal_weakTests_ae hν hr j heavy b bx (u (Fin.last s)).val.2 hSmooth hMatch]
      with t ht ht₀ ht₁ hTopTest
    let W (k : Fin (s+1)) := ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f k.succ t x*φ x) = -(∫ x, f k.castSucc t x*deriv φ x)
    have hTop : W (Fin.last s) := by
      intro φ hφ hφC
      exact (congrArg (fun z : H => ∫ x, z x*φ x) ht₁).trans
        ((hTopTest ⟨φ,hφ,hφC⟩).trans (congrArg (fun z : H => -(∫ x, z x*deriv φ x)) ht₀).symm)
    have hLower (i : Fin s) : W i.castSucc := by
      intro φ hφ hφC
      have h₀ : c i.castSucc (clampTimeInterval hT.le t) = f i.castSucc.castSucc t := ht i.castSucc
      have h₁ : c i.succ (clampTimeInterval hT.le t) = f i.castSucc.succ t := ht i.succ
      exact (congrArg (fun z : H => ∫ x, z x*φ x) h₁).symm.trans
        ((hStrong (clampTimeInterval hT.le t) i φ hφ hφC).trans
          (congrArg (fun z : H => -(∫ x, z x*deriv φ x)) h₀))
    exact Fin.lastCases (motive := W) hTop hLower
  have h := exists_weightedScalarPriceTimeJet_of_coordinates (continuous_cirPriceBandWeight j)
    (cirPriceBandWeight_pos j) hT.le s c f (mul_nonneg (norm_nonneg _) hB) hc hf hTrace hStrong hTests
  refine ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,?_⟩
  filter_upwards [h.choose_spec.2.2,ae_all_iff.2 hf₀,hf₁] with t ht ht₀ ht₁
  exact ⟨fun k => (ht k.castSucc).trans (ht₀ k),(ht (Fin.last (s+1))).trans ht₁⟩

end DufetelleMath.MathematicalFinance
