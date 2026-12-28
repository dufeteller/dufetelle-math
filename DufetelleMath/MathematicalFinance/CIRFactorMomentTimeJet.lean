/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorMomentTimeJetCoordinates
import Foundations.Analysis.WeightedScalarPriceTimeAssembly

/-! The mixed scalar time jet of the original-gamma factor moments. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirMomentMixedJetGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMomentMixedJetSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ 0)
local notation "G" => (zeroTraceTimeGraph («μ» := τ) J 0 : Type)
local notation "H" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) : Type)
local notation "P" => cirZeroTracePriceShift hν hr j heavy

private theorem cirMomentTimeJet_weight_continuous : Continuous (cirPriceBandWeight j) := by
  unfold cirPriceBandWeight
  fun_prop

private theorem cirMomentTimeJet_weight_positive (x : ℝ) : 0 < cirPriceBandWeight j x := Real.exp_pos _

private theorem momentTimeJet_weakTests_of_top (hT : 0 ≤ T) (s : ℕ)
    (c : Fin (s+1) → C(Θ,H)) (f : Fin (s+2) → Lp H 2 τ)
    (hTrace : ∀ i, (fun t => c i (clampTimeInterval hT t)) =ᵐ[τ] f i.castSucc)
    (hLow : ∀ (t : Θ) (i : Fin s) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, c i.succ t x*φ x) = -(∫ x, c i.castSucc t x*deriv φ x))
    (hHigh : ∀ᵐ t ∂τ, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f (Fin.last (s+1)) t x*φ x) = -(∫ x, f (Fin.last s).castSucc t x*deriv φ x)) :
    ∀ᵐ t ∂τ, ∀ (k : Fin (s+1)) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f k.succ t x*φ x) = -(∫ x, f k.castSucc t x*deriv φ x) := by
  filter_upwards [ae_all_iff.2 hTrace,hHigh] with t ht ht'
  let W (k : Fin (s+1)) := ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, f k.succ t x*φ x) = -(∫ x, f k.castSucc t x*deriv φ x)
  have high : W (Fin.last s) := ht'
  have low (i : Fin s) : W i.castSucc := by
    intro φ hφ hφC
    have h₀ : c i.castSucc (clampTimeInterval hT t) = f i.castSucc.castSucc t := ht i.castSucc
    have h₁ : c i.succ (clampTimeInterval hT t) = f i.castSucc.succ t := ht i.succ
    exact (congrArg (fun z : H => ∫ x, z x*φ x) h₁).symm.trans
      ((hLow (clampTimeInterval hT t) i φ hφ hφC).trans
        (congrArg (fun z : H => -(∫ x, z x*deriv φ x)) h₀))
  exact Fin.lastCases (motive := W) high low

/-- The factor-moment jet uses all strong state derivatives through order `s`.
The normalized horizontal energy coordinate supplies the additional square-time derivative. -/
theorem exists_cirFactorMomentTimeJet (hT : 0 < T) (s : ℕ) {ψ ψx : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (iψ : MemLp ψ 2 γ) (iψx : MemLp ψx 2 γ)
    (hψx : ∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y)
    (u : Fin (s+1) → G) {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ k, ‖u k‖ ≤ B)
    (hDeriv : ∀ k : Fin s, HasDerivAt (fun d => P d (u k.castSucc)) (u k.succ) 0) :
    let M := cirClosedEnergyFactorMoment hν hr j heavy iψ 0
    let X := cirClosedEnergyFactorMoment hν hr j heavy iψx 1
    let A := Real.sqrt (∫ y, (ψ y)^2 ∂γ)
    let D := Real.sqrt (∫ y, (ψx y)^2 ∂γ)
    ∃ U : weightedScalarPriceTimeJet (cirMomentTimeJet_weight_continuous j)
      (cirMomentTimeJet_weight_positive j) hT.le s,
      ‖U‖ ≤ max (Real.sqrt 2*A*B) ((s+2 : ℝ)*(max A D*B)) ∧
      (∀ k, (U.val.1 ⟨0,le_rfl,hT.le⟩).val k = 0) ∧
      (∀ᵐ t ∂τ, (∀ k : Fin (s+1), (U.val.2 t).val k.castSucc = M ((u k).val.1 t)) ∧
        (U.val.2 t).val (Fin.last (s+1)) = X ((u (Fin.last s)).val.1 t)) := by
  intro M X A D
  have hTrace (k : Fin (s+1)) := exists_cirZeroTraceFactorMoment hν hr j heavy hT.le iψ (u k)
  let c (k : Fin (s+1)) := (hTrace k).choose
  have hZero (k : Fin (s+1)) : c k ⟨0,le_rfl,hT.le⟩ = 0 := (hTrace k).choose_spec.1
  have hcA (k : Fin (s+1)) : (fun t => c k (clampTimeInterval hT.le t)) =ᵐ[τ]
      fun t => M ((u k).val.1 t) := (hTrace k).choose_spec.2.1
  have hc (k : Fin (s+1)) : ‖c k‖ ≤ Real.sqrt 2*A*B :=
    (hTrace k).choose_spec.2.2.trans (mul_le_mul_of_nonneg_left (hBound k) (by positivity))
  have hStrong (t : Θ) (k : Fin s) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
      (∫ x, c k.succ t x*φ x) = -(∫ x, c k.castSucc t x*deriv φ x) :=
    cirFactorMomentPriceTrace_weakTest hν hr j heavy hT iψ (u k.castSucc) (u k.succ) (hDeriv k)
      (c k.castSucc) (c k.succ) (hcA k.castSucc) (hcA k.succ) t φ hφ hφC
  let f₀ (k : Fin (s+1)) : Lp H 2 τ := M.compLpL 2 τ (u k).val.1
  let f₁ : Lp H 2 τ := X.compLpL 2 τ (u (Fin.last s)).val.1
  let f : Fin (s+2) → Lp H 2 τ := Fin.lastCases f₁ f₀
  have fcast (k : Fin (s+1)) : f k.castSucc = f₀ k :=
    Fin.lastCases_castSucc (motive := fun _ => Lp H 2 τ) (last := f₁) (cast := f₀) k
  have flast : f (Fin.last (s+1)) = f₁ :=
    Fin.lastCases_last (motive := fun _ => Lp H 2 τ) (last := f₁) (cast := f₀)
  have hf₀ (k : Fin (s+1)) : f k.castSucc =ᵐ[τ] fun t => M ((u k).val.1 t) := by
    have H₀ : f₀ k =ᵐ[τ] fun t => M ((u k).val.1 t) := M.coeFn_compLpL (u k).val.1
    have he : f k.castSucc =ᵐ[τ] f₀ k := ae_of_all _ fun t => congrArg (fun z : Lp H 2 τ => z t) (fcast k)
    exact he.trans H₀
  have hf₁ : f (Fin.last (s+1)) =ᵐ[τ] fun t => X ((u (Fin.last s)).val.1 t) := by
    have H₁ : f₁ =ᵐ[τ] fun t => X ((u (Fin.last s)).val.1 t) := X.coeFn_compLpL (u (Fin.last s)).val.1
    have he : f (Fin.last (s+1)) =ᵐ[τ] f₁ := ae_of_all _ fun t => congrArg (fun z : Lp H 2 τ => z t) flast
    exact he.trans H₁
  have hF (k : Fin (s+1)) : (fun t => c k (clampTimeInterval hT.le t)) =ᵐ[τ] f k.castSucc :=
    (hcA k).trans (hf₀ k).symm
  have hu (k : Fin (s+1)) : ‖(u k).val.1‖ ≤ B := (le_max_left _ _ : ‖(u k).val.1‖ ≤ ‖u k‖).trans (hBound k)
  have high : ‖f (Fin.last (s+1))‖ ≤ max A D*B := (congrArg norm flast).le.trans
    ((norm_cirFactorMoment_compLpL_le hν hr j heavy iψx 1 (u (Fin.last s)).val.1).trans
      (mul_le_mul (le_max_right _ _) (hu _) (norm_nonneg _) ((Real.sqrt_nonneg _).trans (le_max_right _ _))))
  have low (k : Fin (s+1)) : ‖f k.castSucc‖ ≤ max A D*B := (congrArg norm (fcast k)).le.trans
    ((norm_cirFactorMoment_compLpL_le hν hr j heavy iψ 0 (u k).val.1).trans
      (mul_le_mul (le_max_left _ _) (hu _) (norm_nonneg _) ((Real.sqrt_nonneg _).trans (le_max_left _ _))))
  have hf : ∀ k : Fin (s+2), ‖f k‖ ≤ max A D*B := Fin.lastCases high low
  have hTop : ∀ᵐ t ∂τ, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f (Fin.last (s+1)) t x*φ x) = -(∫ x, f (Fin.last s).castSucc t x*deriv φ x) := by
    filter_upwards [hf₀ (Fin.last s),hf₁] with t ht₀ ht₁
    intro φ hφ hφC
    have he := cirClosedEnergyFactorPairing_price_weak hν hr j heavy ((u (Fin.last s)).val.1 t) hψ iψ iψx hψx hφ hφC
    exact (congrArg (fun z : H => ∫ x, z x*φ x) ht₁).trans
      (he.trans (congrArg (fun z : H => -(∫ x, z x*deriv φ x)) ht₀).symm)
  have hWeak := momentTimeJet_weakTests_of_top j hT.le s c f hF hStrong hTop
  have h := exists_weightedScalarPriceTimeJet_of_coordinates (cirMomentTimeJet_weight_continuous j)
    (cirMomentTimeJet_weight_positive j) hT.le s c f (show 0 ≤ Real.sqrt 2*A*B by positivity)
    hc hf hF hStrong hWeak
  refine ⟨h.choose,h.choose_spec.1,fun k => (h.choose_spec.2.1 _ k).trans (hZero k),?_⟩
  filter_upwards [h.choose_spec.2.2,ae_all_iff.2 hf₀,hf₁] with t ht ht₀ ht₁
  exact ⟨fun k => (ht k.castSucc).trans (ht₀ k),(ht (Fin.last (s+1))).trans ht₁⟩

end DufetelleMath.MathematicalFinance
