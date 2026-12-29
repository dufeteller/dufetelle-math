/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceForwardEquation

/-! Changing from relative variance to an additive market in the conditional identity and the price marginal. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate T : ℝ}
local notation "Θ" => Icc (0:ℝ) T
local notation "U" => (Θ × ℝ)
local notation "Z" => (ℝ × ℝ)

/-- The target market is the reference variance plus the additive
variation. In the conditional variance identity one may absorb the
reference surface into the bounded price test. -/
theorem IsCIRCalibratedPhysicalSlice.surface {p : ℝ → ℝ} {a v m w : U → ℝ}
    {t : Θ} {ρ : Measure Z} {M : ℝ}
    (h : IsCIRCalibratedPhysicalSlice ν rate 1 p (fun u => v u / a u) m w t ρ)
    (ha : Measurable (fun x => a (t,x))) (hp : ∀ x, 0 < a (t,x))
    (hM : ∀ x, |a (t,x)| ≤ M) :
    IsCIRCalibratedPhysicalSlice ν rate 1 p (fun u => a u + v u - 1) m
      (fun u => a u * (1+w u) - 1) t ρ := by
  refine ⟨h.1,?_⟩
  intro φ B hφ hB
  have hc := h.2 (fun x => φ x * a (t,x)) (B*M) (hφ.mul ha) (fun x => by
    rw [abs_mul]
    exact mul_le_mul (hB x) (hM x) (abs_nonneg _) ((abs_nonneg _).trans (hB x)))
  refine Eq.trans ?_ (hc.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [cirMarketPriceVariance]
    ring
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h₀ := (hp z.1).ne'
    dsimp only
    field_simp
    ring

/-- Scalar forward law with the variance written in additive market
coordinates. The endpoint identity is imposed for every compact smooth test. -/
def IsCIRMovingPriceEquation (hT : 0 < T) (a v : U → ℝ) (ρ : Θ → Measure ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    let b := fun s => ∫ x, cirLogPriceTest φ x *
      (a (clampTimeInterval hT.le s,x) + v (clampTimeInterval hT.le s,x))
        ∂ρ (clampTimeInterval hT.le s)
    IntegrableOn b (Ioc 0 T) ∧ ∀ t : Θ,
      (∫ x, φ x ∂ρ t) - (∫ x, φ x ∂ρ ⟨0,le_rfl,hT.le⟩) = ∫ s in Ioc 0 t.val, b s

theorem IsCIRPriceForwardEquation.surface {hT : 0 < T} {a v : U → ℝ} {ρ : Θ → Measure ℝ}
    (h : IsCIRPriceForwardEquation hT 1 (fun u => a u + v u - 1) ρ) :
    IsCIRMovingPriceEquation hT a v ρ := by
  intro φ hs hc
  have he (u : U) : 1 * (1 + (a u + v u - 1)) = a u + v u := by ring
  simpa only [he] using h φ hs hc

end DufetelleMath.MathematicalFinance
