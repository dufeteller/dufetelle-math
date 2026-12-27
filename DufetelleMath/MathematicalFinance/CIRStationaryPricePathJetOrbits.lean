/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryBoundedPricePath
import DufetelleMath.MathematicalFinance.CIRBochnerCoefficientJetRegularity

/-! Physical coefficient orbit regularity from continuous bounded price jets. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The lifted Bochner class has the original price representative at
almost every time under either energy weight. -/
theorem cirBochnerBoundedPriceCoefficientPath_ae {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool) (hT : 0 ≤ T)
    (b : C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      cirBochnerPriceCoefficientWeight hν hr j heavy hT (cirBoundedPriceCoefficientPath j b) t =ᵐ[
        cirEnergyMeasure ν rate j heavy] fun z => b (projIcc 0 T hT t) z.1 := by
  let B := Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)
  let P := cirPriceCoefficientLiftWeight hν hr j heavy
  let f : C(Icc (0 : ℝ) T,B) := ⟨fun t => P (cirBoundedPriceCoefficient j (b t)),
    P.continuous.comp ((cirBoundedPriceCoefficient j).continuous.comp b.continuous)⟩
  filter_upwards [boundedBochnerTimePath_ae hT f] with t ht
  change boundedBochnerTimePath hT f t =ᵐ[cirEnergyMeasure ν rate j heavy] _
  rw [ht]
  exact cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae j hν hr heavy _

/-- Bounded continuous derivative paths give smooth physical coefficient
orbits with the original derivative classes and a common norm bound. -/
theorem cirBochnerBoundedPriceCoefficientPath_priceJet {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool) (hT : 0 ≤ T)
    (b : ℕ → C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ)) (n : ℕ) {M : ℝ}
    (hM : ∀ k ≤ n, ‖b k‖ ≤ M)
    (K : ℕ → ℝ) (hK : ∀ k, 0 ≤ K k)
    (hD : ∀ k ≤ n, ∀ t, Differentiable ℝ (b k t : ℝ → ℝ))
    (hD' : ∀ k ≤ n, ∀ t x, b (k+1) t x = deriv (b k t : ℝ → ℝ) x)
    (hLip : ∀ k ≤ n, ∀ t x y, ‖b (k+1) t x-b (k+1) t y‖ ≤ K k*|x-y|) :
    let τ := volume.restrict (Ioc 0 T)
    let u (k : ℕ) := cirBochnerPriceCoefficientWeight hν hr j heavy hT (cirBoundedPriceCoefficientPath j (b k))
    let orb := fun d => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d (u 0)
    ContDiff ℝ n orb ∧ ∀ k ≤ n, (iteratedDeriv k orb 0 = u k) ∧ ‖iteratedDeriv k orb 0‖ ≤ M := by
  intro τ u orb
  have h (k : ℕ) (hk : k ≤ n) : ∀ᵐ t ∂τ,
      (u k t =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => b k (projIcc 0 T hT t) z.1) ∧
      (u (k+1) t =ᵐ[cirEnergyMeasure ν rate j heavy]
        fun z => deriv (fun x => b k (projIcc 0 T hT t) x) z.1) ∧
      (∀ y : ℝ, Differentiable ℝ (fun x => b k (projIcc 0 T hT t) x)) ∧
      (∀ x y z : ℝ, ‖deriv (fun s => b k (projIcc 0 T hT t) s) x-
        deriv (fun s => b k (projIcc 0 T hT t) s) y‖ ≤ K k*|x-y|) := by
    filter_upwards [cirBochnerBoundedPriceCoefficientPath_ae hν hr j heavy hT (b k),
      cirBochnerBoundedPriceCoefficientPath_ae hν hr j heavy hT (b (k+1))] with t h₀ h₁
    refine ⟨h₀,?_,fun _ => hD k hk _,?_⟩
    · exact h₁.trans (ae_of_all _ (fun z => hD' k hk _ z.1))
    · intro x y _
      have hx := hD' k hk (projIcc 0 T hT t) x
      have hy := hD' k hk (projIcc 0 T hT t) y
      simpa only [hx,hy] using hLip k hk (projIcc 0 T hT t) x y
  obtain ⟨hOrbit,hDer⟩ := contDiff_cirBochnerPriceShiftCoefficient_of_profileJet τ
    (lt_trans zero_lt_one hν) hr j heavy u n (fun k t z => b k (projIcc 0 T hT t) z.1) K hK h
  refine ⟨hOrbit,fun k hk => ?_⟩
  have he : iteratedDeriv k orb 0 = u k := by
    have he := congrFun (hDer k hk) 0
    change iteratedDeriv k orb 0 = cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ 0 (u k) at he
    rw [cirBochnerPriceShiftCoefficient_zero,ContinuousLinearMap.id_apply] at he
    exact he
  refine ⟨he,?_⟩
  rw [he]
  exact ((norm_cirBochnerPriceCoefficientWeight_le hν hr j heavy hT (cirBoundedPriceCoefficientPath j (b k))).trans
    (norm_cirBoundedPriceCoefficientPath_le j (b k))).trans (hM k hk)

end DufetelleMath.MathematicalFinance
