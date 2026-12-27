/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedPositiveInput

/-! Enter the four physical perturbations into the direction space, retaining
the positive-factor subprofile whenever variance is independent of price. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T ε : ℝ} {s : ℕ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "V" => cirJointVarianceValue

def IsCIRPhysicalJointDirection (s : ℕ) (ε : ℝ) (v : Θ → State → ℝ) : Prop :=
  (∀ t, ContDiffOn ℝ ∞ (v t) {z : State | 0 < z.2}) ∧
  (∀ k ≤ s+1, ∀ t x y, 0 < y → ‖iteratedDeriv k (fun r => v t (r,y)) x‖ ≤ ε) ∧
  (∀ k ≤ s+1, ∀ x y, 0 < y → Continuous (fun t => iteratedDeriv k (fun r => v t (r,y)) x))

private theorem derivative_read {d : Dir} {v : Θ → State → ℝ}
    (hd : ∀ t x y, 0 < y → V d t (x,y) = v t (x,y)) (t : Θ) (x y : ℝ) (hy : 0 < y) :
    deriv (fun z => V d t (x,z)) y = deriv (fun z => v t (x,z)) y := by
  have he : (fun z => V d t (x,z)) =ᶠ[𝓝 y] fun z => v t (x,z) :=
    (eventually_gt_nhds hy).mono fun z hz => hd t x z hz
  exact he.deriv_eq

/-- All four raw fields are recovered on the open half-plane with no
increase in their bound. The extra derivative assumptions only enter the
last implication concerning P3 and P4. -/
theorem exists_cirPhysicalPerturbation (s : ℕ) {b e : Θ → ℝ → ℝ} {v ρ : Θ → State → ℝ}
    (hb : IsCIRFactorCoefficient b ε) (he : IsCIRFactorCoefficient e ε)
    (hd : ∀ t y, 0 < y → ‖y*deriv (e t) y‖ ≤ ε)
    (hc : ∀ y, 0 < y → Continuous (fun t => y*deriv (e t) y))
    (hv : IsCIRPhysicalJointDirection s ε v) (hr : IsCIRPhysicalJointDirection s ε ρ) :
    ∃ u : cirFactorDirections T × cirJointVarianceDirections T s × cirJointVarianceDirections T s,
      ‖u‖ ≤ ε ∧
      (∀ t x y, 0 < y → cirFactorDirectionB u.1 t y = b t y ∧
        cirFactorDirectionE u.1 t y = e t y ∧ V u.2.1 t (x,y) = v t (x,y) ∧
        V u.2.2 t (x,y) = ρ t (x,y)) ∧
      ∀ M : ℝ, (∀ t x y, 0 < y → v t (x,y) = v t (0,y)) →
        (∀ t y, 0 < y → |deriv (fun z => v t (0,z)) y| ≤ M) →
        (∀ t x y, 0 < y → |deriv (fun z => ρ t (x,z)) y| ≤ M) →
        IsCIRPositiveDirection M u := by
  obtain ⟨f,hf,hfe⟩ := exists_cirFactorDirection he hb hd hc
  obtain ⟨g,hg,hge⟩ := exists_cirJointVarianceDirection s v hv.1 hb.nonneg hv.2.1 hv.2.2
  obtain ⟨j,hj,hje⟩ := exists_cirJointVarianceDirection s ρ hr.1 hb.nonneg hr.2.1 hr.2.2
  refine ⟨(f,g,j),?_,fun t x y hy => ⟨(hfe t y hy).2.1,(hfe t y hy).1,
    hge t x y hy,hje t x y hy⟩,?_⟩
  · exact max_le hf (max_le hg hj)
  intro M hi h₁ h₂
  exact ⟨fun t x y hy => (hge t x y hy).trans ((hi t x y hy).trans (hge t 0 y hy).symm),
    fun t y hy => (congrArg abs (derivative_read hge t 0 y hy)).trans_le (h₁ t y hy),
    fun t x y hy => (congrArg abs (derivative_read hje t x y hy)).trans_le (h₂ t x y hy)⟩

end DufetelleMath.MathematicalFinance
