/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinkedIncrements
import DufetelleMath.MathematicalFinance.CIRForwardInitialMarkets

/-! Uniform radii for the locally unique solution with its identified increments. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀
local notation "P₀" => (∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)

/-- The state and market radii are fixed before the choice of the initial interval. -/
def HasCIRInitialLinkedIncrements (n : ℕ) (hs : 2 ≤ n+1) (a : ℝ) (q c : B) (P : P₀)
    (stationary : Bool) (τ tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) : Prop :=
  ∃ Q C H r d ε : ℝ, 0 < r ∧ 0 < d ∧ 0 < ε ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRLinkedState hν hr ht n a q c hs Q C (P t) H stationary r d ε tol p ξ
      (HasCIRPhysicalIncrementBranch hν hr ht n hs ε tol)

private theorem exists_linked_duration {τ H γ K : ℝ} (hτ : 0 < τ) (hH : 0 ≤ H) (hγ : 0 < γ)
    (stationary : Bool) : ∃ u, 0 < u ∧ u ≤ τ ∧ (stationary = false → u = τ) ∧
      (stationary = true → ∀ t, t ≤ u → H*(K*Real.sqrt t) ≤ γ) := by
  cases stationary
  · exact ⟨τ,hτ,le_rfl,fun _ => rfl,fun h => by cases h⟩
  obtain ⟨u,hu,hle,hb⟩ := exists_cirShortDuration hτ hH (le_max_left 0 K) hγ
  refine ⟨u,hu,hle,(fun h => by cases h),fun _ t ht => ?_⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.sqrt_nonneg t)) hH).trans (hb t ht)

/-- Keep the radius estimates while passing through positivity, mass
conservation and both forward equations. A stationary center can
require a shorter duration, the compensated duration stays unchanged. -/
theorem HasCIRSmallInitialMarketBranches.linkedIncrements
    (n : ℕ) (hs : 2 ≤ n+1) (a : ℝ) (q c : B) (Q C : ℝ) (P : P₀)
    (stationary : Bool) (τ ξ : ℝ) (p : ℝ → ℝ → ℝ) {κ β δ : ℝ}
    (hτ : 0 < τ)
    (hjet : ∀ t : I, IsCIRBoundedPriceJet (volume.restrict (Ioc 0 t.val)) q (n+1) Q ∧
      IsCIRBoundedPriceJet (volume.restrict (Ioc 0 t.val)) c (n+2) C)
    (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hrf : ∀ t : I, HasCIRLightReference hν hr ξ ((0 : ℤ) : ℝ) a q c κ β stationary (P t 0))
    (he : 0 < δ) (htol : IsCIRLightTolerance hν hr ξ ((0 : ℤ) : ℝ) a Q C κ δ)
    (hp : ∀ t : I, IsCIRProbabilityReference ν rate (p t.val))
    (hbal : ∀ (t : I) (ht : 0 < t.val), HasCIRMassBalance (ν := ν) (rate := rate) ht
      ((0 : ℤ) : ℝ) p (P t 0))
    (hreg : ∀ t : I, IsCIRRegularReference ν rate t.val p)
    (hc : Measurable (fun s : ℝ × ℝ => c 0 s.1 s.2) ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ t x, |c 0 t x| ≤ L)
    (hm : ∀ (t : I) (_ht : 0 < t.val), HasCIRMovingLightReference hν hr ξ
      ((0 : ℤ) : ℝ) a q c stationary p (P t 0))
    (h : HasCIRSmallInitialMarketBranches hν hr n hs a q c Q C P stationary τ
      (cirIncrementJetTolerance δ)) :
    ∃ u, 0 < u ∧ u ≤ τ ∧ (stationary = false → u = τ) ∧
      HasCIRInitialLinkedIncrements hν hr n hs a q c P stationary u (cirIncrementJetTolerance δ) p ξ := by
  obtain ⟨H,r,d,ε,γ,hH,hr₀',hd,hε,rad,hi,hv⟩ := h
  let A := cirNormalizedPriceFactor ν rate a
  obtain ⟨u,hu,hle,heq,hsmall⟩ := exists_linked_duration
    (K := cirPureCenterBudget hν hr n A Q C) hτ hH rad.1.forcing_pos stationary
  refine ⟨u,hu,hle,heq,Q,C,H,r,d,ε,hr₀',hd,hε,?_⟩
  intro t ht hu'
  have hj := hjet t
  have hr₀ := hv t ht (hu'.trans hle)
  have hpos := HasCIRReferenceMarketBranch.positive hν hr ht n a q c hs ξ stationary (P t)
    H r d ε γ hj.1 hj.2 hκ hβ (hrf t) he htol hr₀.1 rad hi hr₀.2
  let tol := cirIncrementJetTolerance δ
  have hprob := HasCIRPositiveMarketBranch.probability hν hr ht n a q c hs Q C (P t)
    H stationary r d ε tol p (fun s => hp ⟨s.val,s.property.1,s.property.2.trans t.property.2⟩)
    (hbal t ht) hpos
  have hfw := HasCIRProbabilityMarketBranch.forward hν hr ht n a q c hs Q C (P t)
    H stationary r d ε tol p ξ (hreg t) hc hj.1 hj.2 (hm t ht) hprob
  refine HasCIRForwardMarketBranch.linkedIncrements hν hr ht n a q c hs Q C (P t) H stationary
    r d ε tol γ p ξ (cirIncrementJetTolerance_pos he) hr₀.1 rad hi ?_ hfw
  intro hs₀ y hy
  have hz := cirScalarPriceTimeAlgebra_one_center ht n hs
  exact (mul_le_mul_of_nonneg_left (hz.norm_pureSource_le hν hr n A hj.1 hj.2 hy) hH).trans
    (hsmall hs₀ t.val hu')

end DufetelleMath.MathematicalFinance
