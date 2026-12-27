/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeFactorMomentWeakTests
import DufetelleMath.MathematicalFinance.CIRFactorMomentTimeJetCoordinates
import Foundations.Analysis.WeightedScalarPriceTimeAssembly

/-! The mixed scalar gamma moment jet of an arbitrary compatible physical price jet. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPhysicalScalarMomentGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPhysicalScalarMomentSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

theorem continuous_cirPriceBandWeight (j : ℝ) : Continuous (cirPriceBandWeight j) := by
  unfold cirPriceBandWeight
  fun_prop

theorem cirPriceBandWeight_pos (j x : ℝ) : 0 < cirPriceBandWeight j x := Real.exp_pos _

/-- All lower moment derivatives arise from the continuous physical state, and
the upper square-time derivative is its matched horizontal energy pairing. -/
theorem exists_cirTimeEnergyScalarMomentJet (hT : 0 < T) (s : ℕ) {ψ ψx : ℝ → ℝ}
    (hψS : ContDiff ℝ ∞ ψ) (hψ : MemLp ψ 2 γ) (hψx : MemLp ψx 2 γ)
    (hMatch : ∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y)
    (u : Fin (s+1) → timeContinuousImageGraph hT.le S)
    {B : ℝ} (hB : 0 ≤ B) (hNorm : ∀ k, ‖u k‖ ≤ B)
    (hWeak : ∀ (i : Fin s) (test : cirInteriorTests),
      (cirPriceValueTest ν₀ hr j heavy test).compLpL 2 τ (u i.succ).val.2 =
        (cirPriceWeakDerivativeTest ν₀ hr j heavy test).compLpL 2 τ (u i.castSucc).val.2) :
    let P := cirPivotFactorPairing hν hr j heavy hψ
    let M := cirClosedEnergyFactorMoment hν hr j heavy hψ 0
    let X := cirClosedEnergyFactorMoment hν hr j heavy hψx 1
    let A := Real.sqrt (∫ y, (ψ y)^2 ∂γ)
    let D := Real.sqrt (∫ y, (ψx y)^2 ∂γ)
    ∃ U : weightedScalarPriceTimeJet (continuous_cirPriceBandWeight j) (cirPriceBandWeight_pos j) hT.le s,
      ‖U‖ ≤ max (A*B) ((s+2 : ℝ)*(max A D*B)) ∧
      (∀ t (k : Fin (s+1)), (U.val.1 t).val k = P ((u k).val.1 t)) ∧
      (∀ᵐ t ∂τ, (∀ k : Fin (s+1), (U.val.2 t).val k.castSucc = M ((u k).val.2 t)) ∧
        (U.val.2 t).val (Fin.last (s+1)) = X ((u (Fin.last s)).val.2 t)) := by
  intro P M X A D
  let c (k : Fin (s+1)) : C(Θ,H) :=
    ⟨fun t => P ((u k).val.1 t), P.continuous.comp (u k).val.1.continuous⟩
  let f₀ (k : Fin (s+1)) : Lp H 2 τ := M.compLpL 2 τ (u k).val.2
  let f₁ : Lp H 2 τ := X.compLpL 2 τ (u (Fin.last s)).val.2
  let f : Fin (s+2) → Lp H 2 τ := Fin.lastCases f₁ f₀
  have fcast (k : Fin (s+1)) : f k.castSucc = f₀ k :=
    Fin.lastCases_castSucc (motive := fun _ => Lp H 2 τ) (last := f₁) (cast := f₀) k
  have flast : f (Fin.last (s+1)) = f₁ :=
    Fin.lastCases_last (motive := fun _ => Lp H 2 τ) (last := f₁) (cast := f₀)
  have hc (k : Fin (s+1)) : ‖c k‖ ≤ A*B := (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
    (P.le_opNorm _).trans (mul_le_mul (norm_cirPivotFactorPairing_le hν hr j heavy hψ)
      ((ContinuousMap.norm_coe_le_norm (u k).val.1 t).trans
        ((le_max_left _ _ : ‖(u k).val.1‖ ≤ ‖u k‖).trans (hNorm k)))
      (norm_nonneg _) (Real.sqrt_nonneg _))
  have hsquare (k : Fin (s+1)) : ‖(u k).val.2‖ ≤ B :=
    (le_max_right _ _ : ‖(u k).val.2‖ ≤ ‖u k‖).trans (hNorm k)
  have hhigh : ‖f (Fin.last (s+1))‖ ≤ max A D*B := (congrArg norm flast).le.trans
    ((norm_cirFactorMoment_compLpL_le hν hr j heavy hψx 1 (u (Fin.last s)).val.2).trans
      (mul_le_mul (le_max_right _ _) (hsquare _) (norm_nonneg _) ((Real.sqrt_nonneg _).trans (le_max_right _ _))))
  have hlow (k : Fin (s+1)) : ‖f k.castSucc‖ ≤ max A D*B := (congrArg norm (fcast k)).le.trans
    ((norm_cirFactorMoment_compLpL_le hν hr j heavy hψ 0 (u k).val.2).trans
      (mul_le_mul (le_max_left _ _) (hsquare _) (norm_nonneg _) ((Real.sqrt_nonneg _).trans (le_max_left _ _))))
  have hf : ∀ k : Fin (s+2), ‖f k‖ ≤ max A D*B := Fin.lastCases hhigh hlow
  have hf₀ (k : Fin (s+1)) : f k.castSucc =ᵐ[τ] fun t => M ((u k).val.2 t) := by
    have hc₀ : f k.castSucc =ᵐ[τ] f₀ k := ae_of_all τ fun t =>
      congrArg (fun z : Lp H 2 τ => z t) (fcast k)
    exact hc₀.trans (M.coeFn_compLpL (u k).val.2)
  have hf₁ : f (Fin.last (s+1)) =ᵐ[τ] fun t => X ((u (Fin.last s)).val.2 t) := by
    have hc₁ : f (Fin.last (s+1)) =ᵐ[τ] f₁ := ae_of_all τ fun t =>
      congrArg (fun z : Lp H 2 τ => z t) flast
    exact hc₁.trans (X.coeFn_compLpL (u (Fin.last s)).val.2)
  have hTrace (k : Fin (s+1)) : (fun t => c k (clampTimeInterval hT.le t)) =ᵐ[τ] f k.castSucc := by
    have hc₀ : f₀ k =ᵐ[τ] f k.castSucc := ae_of_all τ fun t =>
      congrArg (fun z : Lp H 2 τ => z t) (fcast k).symm
    exact (cirTimeEnergyFactorMoment_trace_ae hν hr j heavy hT.le hψ (u k)).trans hc₀
  have hStrong (t : Θ) (i : Fin s) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
      (∫ x, c i.succ t x*φ x) = -(∫ x, c i.castSucc t x*deriv φ x) :=
    cirTimeEnergyFactorMoment_weakTest hν hr j heavy hT hψS hψ (u i.castSucc) (u i.succ) (hWeak i) t ⟨φ,hφ,hφC⟩
  have hTests : ∀ᵐ t ∂τ, ∀ (k : Fin (s+1)) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f k.succ t x*φ x) = -(∫ x, f k.castSucc t x*deriv φ x) := by
    filter_upwards [ae_all_iff.2 hTrace,hf₀ (Fin.last s),hf₁] with t ht ht₀ ht₁
    let W (k : Fin (s+1)) := ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f k.succ t x*φ x) = -(∫ x, f k.castSucc t x*deriv φ x)
    have hTop : W (Fin.last s) := by
      intro φ hφ hφC
      exact (congrArg (fun z : H => ∫ x, z x*φ x) ht₁).trans
        ((cirClosedEnergyFactorPairing_price_weak hν hr j heavy ((u (Fin.last s)).val.2 t)
          hψS hψ hψx hMatch hφ hφC).trans (congrArg (fun z : H => -(∫ x, z x*deriv φ x)) ht₀).symm)
    have hLower (i : Fin s) : W i.castSucc := by
      intro φ hφ hφC
      have h₀ : c i.castSucc (clampTimeInterval hT.le t) = f i.castSucc.castSucc t := ht i.castSucc
      have h₁ : c i.succ (clampTimeInterval hT.le t) = f i.castSucc.succ t := ht i.succ
      exact (congrArg (fun z : H => ∫ x, z x*φ x) h₁).symm.trans
        ((hStrong (clampTimeInterval hT.le t) i φ hφ hφC).trans
          (congrArg (fun z : H => -(∫ x, z x*deriv φ x)) h₀))
    exact Fin.lastCases (motive := W) hTop hLower
  have h := exists_weightedScalarPriceTimeJet_of_coordinates (continuous_cirPriceBandWeight j)
    (cirPriceBandWeight_pos j) hT.le s c f (show 0 ≤ A*B by positivity) hc hf hTrace hStrong hTests
  refine ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,?_⟩
  filter_upwards [h.choose_spec.2.2,ae_all_iff.2 hf₀,hf₁] with t ht ht₀ ht₁
  exact ⟨fun k => (ht k.castSucc).trans (ht₀ k),(ht (Fin.last (s+1))).trans ht₁⟩

end DufetelleMath.MathematicalFinance
