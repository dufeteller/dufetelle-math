/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformPhysicalPricePathOrbits
import DufetelleMath.MathematicalFinance.CIRStationaryOperatorScoreOrbits

/-! Strong uniformly bounded coefficient orbits at the stationary initial-price reference. -/

open Set MeasureTheory
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The actual stationary price paths have strong uniform Bochner jets when the fixed
correlation has a common spatial derivative budget. -/
theorem exists_cirStationaryInitialPriceOrbitEnvelope {a b ν rate ξ M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (hM : 0 ≤ M) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ} (hT : 0 ≤ T) (j : ℝ) (heavy : Bool)
      (ρ : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))
      (_hρ : ∀ t, ContDiff ℝ (n+2 : ℕ) (ρ t : ℝ → ℝ))
      (_hρB : ∀ k ≤ n+2, ∀ t x, ‖iteratedDeriv k (ρ t : ℝ → ℝ) x‖ ≤ M),
      let τ := volume.restrict (Ioc 0 T)
      let p (F : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ)) :=
        cirBochnerPriceCoefficientWeight hν hr j heavy hT (cirBoundedPriceCoefficientPath j F)
      let A := p (ContinuousMap.const _ (BoundedContinuousFunction.const ℝ a))
      let D := p (cirStationaryBoundedPriceDriftPath ha hb)
      let C := p (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ)
      let L := p (cirStationaryOperatorPriceScorePath hb j)
      let Q := p 0
      let σ := cirStationaryVerticalBochnerTestScore hν (rate := rate) j heavy hT
      ∀ w ∈ ({A,D,C,L,σ,Q} : Set _),
        let O := fun d => cirBochnerPriceShiftCoefficient (zero_lt_one.trans hν) hr j heavy τ d w
        ContDiff ℝ n O ∧ ∀ k ≤ n, ‖iteratedDeriv k O 0‖ ≤ B := by
  obtain ⟨B_D,B_L,hB_D,hB_L,hOrbit⟩ := exists_cirStationaryOperatorScorePhysicalOrbits hν hr ha hb n
  let scale := Real.sqrt a*ξ*Real.sqrt (rate/ν)
  let C₀ := ‖scale‖*M
  let B := 1+a+B_D+B_L+C₀
  have hC₀ : 0 ≤ C₀ := mul_nonneg (norm_nonneg _) hM
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B,hB,?_⟩
  intro T hT j heavy ρ hρ hρB τ p A D C L Q σ w hw
  let I := Icc (0 : ℝ) T
  let shift := cirBochnerPriceShiftCoefficient (zero_lt_one.trans hν) hr j heavy τ
  let O := fun w d => shift d w
  have hConst (c : ℝ) :
      let Z := p (ContinuousMap.const I (BoundedContinuousFunction.const ℝ c))
      ContDiff ℝ n (O Z) ∧ ∀ k ≤ n, ‖iteratedDeriv k (O Z) 0‖ ≤ ‖c‖ := by
    have hS (t : I) : ContDiff ℝ (n+2 : ℕ) (fun _ : ℝ => c) := contDiff_const
    have hN (k : ℕ) (_ : k ≤ n+2) (t : I) (x : ℝ) : ‖iteratedDeriv k (fun _ : ℝ => c) x‖ ≤ ‖c‖ := by
      cases k
      · rw [iteratedDeriv_zero]
      · simpa only [iteratedDeriv_const,Nat.add_one_ne_zero,ite_false,norm_zero,Pi.zero_apply] using norm_nonneg c
    exact cirBochnerBoundedPriceCoefficientPath_uniformPriceJet hν hr hT j heavy
      (ContinuousMap.const I (BoundedContinuousFunction.const ℝ c)) n (norm_nonneg c) hS hN
  have hA' : ContDiff ℝ n (O A) ∧ ∀ k ≤ n, ‖iteratedDeriv k (O A) 0‖ ≤ a := by
    simpa only [Real.norm_of_nonneg ha] using hConst a
  have hQ' : ContDiff ℝ n (O Q) ∧ ∀ k ≤ n, ‖iteratedDeriv k (O Q) 0‖ ≤ 0 := by
    have hz : ContinuousMap.const I (BoundedContinuousFunction.const ℝ (0 : ℝ)) = 0 := by ext t x; rfl
    simpa only [hz,norm_zero] using hConst 0
  let c := cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ
  have hc (t : I) : ContDiff ℝ (n+2 : ℕ) (c t : ℝ → ℝ) :=
    contDiff_const.smul (hρ t)
  have hcb (k : ℕ) (hk : k ≤ n+2) (t : I) (x : ℝ) : ‖iteratedDeriv k (c t : ℝ → ℝ) x‖ ≤ C₀ := by
    change ‖iteratedDeriv k (scale • (ρ t : ℝ → ℝ)) x‖ ≤ ‖scale‖*M
    rw [iteratedDeriv_const_smul_field,norm_smul]
    exact mul_le_mul_of_nonneg_left (hρB k hk t x) (norm_nonneg _)
  have hC' : ContDiff ℝ n (O C) ∧ ∀ k ≤ n, ‖iteratedDeriv k (O C) 0‖ ≤ C₀ :=
    cirBochnerBoundedPriceCoefficientPath_uniformPriceJet hν hr hT j heavy c n hC₀ hc hcb
  have hD' : ContDiff ℝ n (O D) ∧ ∀ k ≤ n, ‖iteratedDeriv k (O D) 0‖ ≤ B_D := (hOrbit T hT j heavy).1
  have hL' : ContDiff ℝ n (O L) ∧ ∀ k ≤ n, ‖iteratedDeriv k (O L) 0‖ ≤ B_L := (hOrbit T hT j heavy).2
  have hσ' : ContDiff ℝ n (O σ) ∧ ∀ k ≤ n, ‖iteratedDeriv k (O σ) 0‖ ≤ 1 := by
    have he : O σ = fun _ => σ := funext (cirStationaryVerticalBochnerTestScore_priceShift hν hr j heavy hT)
    rw [he]
    refine ⟨contDiff_const,fun k _ => ?_⟩
    cases k with
    | zero =>
      rw [iteratedDeriv_zero]
      exact norm_cirStationaryVerticalBochnerTestScore_le (rate := rate) hν j hT heavy
    | succ k => simp [iteratedDeriv_const]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨hA'.1,fun k hk => (hA'.2 k hk).trans (by dsimp only [B]; linarith)⟩
  · exact ⟨hD'.1,fun k hk => (hD'.2 k hk).trans (by dsimp only [B]; linarith)⟩
  · exact ⟨hC'.1,fun k hk => (hC'.2 k hk).trans (by dsimp only [B]; linarith)⟩
  · exact ⟨hL'.1,fun k hk => (hL'.2 k hk).trans (by dsimp only [B]; linarith)⟩
  · exact ⟨hσ'.1,fun k hk => (hσ'.2 k hk).trans (by dsimp only [B]; linarith)⟩
  · exact ⟨hQ'.1,fun k hk => (hQ'.2 k hk).trans hB⟩

end DufetelleMath.MathematicalFinance
