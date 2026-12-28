/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRForwardPriceTest
import DufetelleMath.MathematicalFinance.CIRCalibratedPhysicalSlice

/-! Scalar Fokker–Planck equation under the actual log-price marginal. -/

open Filter MeasureTheory Set
open scoped Topology ContDiff

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 < T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "U" => (Θ × ℝ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "t[" s "]" => clampTimeInterval hT.le s

/-- The scalar weak equation with market variance a(1+h), for all
compact smooth log-price tests from time zero up to any date. -/
def IsCIRPriceForwardEquation (a : ℝ) (h : U → ℝ) (m : Θ → Measure ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    let b := fun s => ∫ x, cirLogPriceTest φ x * (a * (1 + h (t[s],x))) ∂m t[s]
    IntegrableOn b (Ioc 0 T) ∧ ∀ t : Θ,
      (∫ x, φ x ∂m t) - (∫ x, φ x ∂m ⟨0,le_rfl,hT.le⟩) = ∫ s in Ioc 0 t.val, b s

theorem IsCIRPhysicalForwardEquation.marginal {ν rate ξ M N a : ℝ}
    {A C : ℝ → ℝ → ℝ} {ρ : Θ → Measure Z}
    (he : IsCIRPhysicalForwardEquation hT ν rate ξ A C ρ)
    (hρ : HasCIRSpaceTimeLaw ρ)
    (hc : ∀ᵐ t ∂τ, Continuous (A t) ∧ Continuous (C t) ∧
      ∀ x, |A t x| ≤ M ∧ |C t x| ≤ N)
    (p : ℝ → ℝ → ℝ) (h m w : U → ℝ)
    (hh : ∀ t, Continuous (fun x => h (t,x)))
    (ha : ∀ s x, A s x = a * (1 + w (t[s],x)))
    (hcal : ∀ t : Θ, IsCIRCalibratedPhysicalSlice ν rate a (p t.val) h m w t (ρ t)) :
    IsCIRPriceForwardEquation hT a h (fun t => (ρ t).map Prod.fst) := by
  intro φ hφ cφ b
  have hd := (contDiff_infty_iff_deriv.mp hφ).2
  have hD : Continuous (cirLogPriceTest φ) :=
    ((hd.continuous_deriv (by simp)).sub hd.continuous).div_const 2
  have cD : HasCompactSupport (cirLogPriceTest φ) := by
    unfold cirLogPriceTest
    simp only [div_eq_mul_inv]
    exact (cφ.deriv.deriv.sub cφ.deriv).mul_right
  obtain ⟨B,hB⟩ := cD.exists_bound_of_continuous hD
  have h₀ := IsCIRPhysicalForwardEquation.price hT he hρ hc φ hφ cφ
  have eq (s : ℝ) :
      (∫ z, cirLogPriceTest φ z.1 * ((rate*z.2/ν)*A s z.1) ∂ρ t[s]) = b s := by
    refine Eq.trans ?_ ((hcal t[s]).2 (cirLogPriceTest φ) B hD.measurable hB |>.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ha,cirMarketPriceVariance]
      ring
    · have hm := hD.mul ((continuous_const (y := a)).mul ((continuous_const (y := (1 : ℝ))).add (hh t[s])))
      exact (integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable).symm
  have eq' (t : Θ) : (∫ x, φ x ∂(ρ t).map Prod.fst) = ∫ z, φ z.1 ∂ρ t :=
    integral_map measurable_fst.aemeasurable hφ.continuous.aestronglyMeasurable
  refine ⟨h₀.1.congr (Eventually.of_forall eq),?_⟩
  intro t
  exact (congrArg₂ (· - ·) (eq' t) (eq' ⟨0,le_rfl,hT.le⟩)).trans
    ((h₀.2 t).trans (integral_congr_ae (Eventually.of_forall eq)))

end DufetelleMath.MathematicalFinance
