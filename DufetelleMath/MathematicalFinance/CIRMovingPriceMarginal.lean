/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPriceScale
import DufetelleMath.MathematicalFinance.CIRSpaceTimeCoefficients

/-! Projection of the calibrated joint equation to the moving price marginal. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate T ξ : ℝ} (hT : 0 < T)
local notation "Θ" => Icc (0:ℝ) T
local notation "U" => (Θ × ℝ)
local notation "Z" => (ℝ × ℝ)
local notation "π[" s "]" => clampTimeInterval hT.le s

private theorem abs_mul_one_add_bound {x y M ε : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ ε) :
    |x * (1+y)| ≤ M * (1+ε) := by
  rw [abs_mul]
  exact mul_le_mul hx ((abs_add_le _ _).trans (add_le_add (by simp) hy))
    (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Projecting the joint forward equation gives the additive local variance
equation on the actual price marginal at every time. -/
theorem cirMovingPrice_marginal {M N ε : ℝ} {β : ℝ} (a c v m w y : U → ℝ)
    (ρ : Θ → Measure Z) (hρ : HasCIRSpaceTimeLaw ρ)
    (he : IsCIRPhysicalForwardEquation hT ν rate ξ
      (fun t x => a (π[t],x) * (1+w (π[t],x))) (fun t x => c (π[t],x) * (1+y (π[t],x))) ρ)
    (ha : ∀ t, Continuous (fun x => a (t,x))) (hc : ∀ t, Continuous (fun x => c (t,x)))
    (hv : ∀ t, Continuous (fun x => v (t,x)))
    (hw : ∀ t, Continuous (fun x => w (t,x))) (hy : ∀ t, Continuous (fun x => y (t,x)))
    (hb : ∀ t x, |a (t,x)| ≤ M ∧ |c (t,x)| ≤ N ∧ |w (t,x)| ≤ ε ∧ |y (t,x)| ≤ ε)
    (hcal : ∀ t, IsCIRCalibratedPhysicalSlice ν rate 1 (cirStationaryPriceDensity β)
      (fun z => a z + v z - 1) m (fun z => a z * (1+w z) - 1) t (ρ t)) :
    IsCIRMovingPriceEquation hT a v (fun t => (ρ t).map Prod.fst) := by
  apply IsCIRPriceForwardEquation.surface
  refine IsCIRPhysicalForwardEquation.marginal hT (M:=M*(1+ε)) (N:=N*(1+ε))
    he hρ ?_ (fun _ => cirStationaryPriceDensity β) (fun u => a u + v u - 1) m
    (fun u => a u * (1 + w u) - 1) (fun t => ((ha t).add (hv t)).sub continuous_const)
    (fun s x => by ring) hcal
  refine ae_of_all _ fun t => ⟨(ha π[t]).mul (continuous_const.add (hw π[t])),
    (hc π[t]).mul (continuous_const.add (hy π[t])), ?_⟩
  intro x
  have b := hb π[t] x
  exact ⟨abs_mul_one_add_bound b.1 b.2.2.1,abs_mul_one_add_bound b.2.1 b.2.2.2⟩

end DufetelleMath.MathematicalFinance
