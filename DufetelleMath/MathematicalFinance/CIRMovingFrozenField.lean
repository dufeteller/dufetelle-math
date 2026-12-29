/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFieldRegularity
import DufetelleMath.MathematicalFinance.CIRFrozenPriceBounds
import DufetelleMath.MathematicalFinance.CIRRepairedField

/-! Lower variance, original correlation and uniform price regularity of calibrated moving fields. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open scoped NNReal
variable {ν rate T ξ a₀ a₁ r : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  {n : ℕ} {a ρ : Icc (0:ℝ) T → ℝ → ℝ}
  (h : CIRMovingMarketData n a ρ a₀ a₁ r)
local notation "Θ" => Icc (0:ℝ) T
local notation "U" => (Θ × ℝ)
local notation "cl" => clampTimeInterval hT.le
local notation "c" => cirMovingMarketTransport a ρ ν rate ξ
local notation "A[" w "]" => (fun t x => a (cl t) x * (1+w (cl t,x)))
local notation "C[" y "]" => (fun t x => c (cl t) x * (1+y (cl t,x)))
local notation "V[" w "]" => (fun z : ℝ × ℝ => rate/ν * A[w] z.1 z.2)
local notation "Cor" => (fun z : ℝ × ℝ => ρ (cl z.1) z.2)

include hν hr h in
/-- The clamped coefficients have the original correlation and uniform
positive variance bounds. The rate normalization is kept in the field. -/
theorem cirMovingMarket_frozenField {g m k w y : U → ℝ} {M : ℝ}
    (he : IsCIRRelativeCalibration g m k w y) (hw : Continuous w)
    (hd : ∀ t, Differentiable ℝ fun x => w (t,x))
    (hM : ∀ t x, |deriv (fun u => w (t,u)) x| ≤ M) :
    IsCIRFrozenField ν rate ξ A[w] C[y] V[w] Cor := by
  have hrν := div_pos hr (zero_lt_one.trans hν)
  have hc : Continuous (fun z : ℝ × ℝ => (cl z.1,z.2)) :=
    ((cl).continuous.comp continuous_fst).prodMk continuous_snd
  have ha := (cirMovingMarket_regular h.varianceJets).1
  obtain ⟨hρ,K,hK⟩ := cirMovingMarket_regular h.correlationJets
  obtain ⟨L,hL⟩ := cirMovingMarket_product_regular («c»:=rate/ν) h.varianceJets hd
    (fun t x => (he.multiplier_bounds (t,x)).1) hM
  have hp : 0 < rate/ν * (a₀ * (1/6)) := mul_pos hrν (mul_pos h.positive (by norm_num))
  have hl (z : ℝ × ℝ) : rate/ν * (a₀ * (1/6)) ≤ V[w] z :=
    mul_le_mul_of_nonneg_left (mul_le_mul (h.bounds _ _).1
      (he.variance_bounds _).1.1 (by norm_num) (h.positive.le.trans (h.bounds _ _).1)) hrν.le
  refine ⟨fun _ _ => rfl,?_,(continuous_const.mul
    ((ha.comp hc).mul (continuous_const.add (hw.comp hc)))).measurable,
    (hρ.comp hc).measurable, fun z => hp.trans_le (hl z),
    ⟨rate/ν * (a₁ * (9/2)),?_⟩,
    ⟨r,(abs_nonneg _).trans (h.correlation ⟨0,le_rfl,hT.le⟩ 0),h.gap,fun z => h.correlation _ _⟩,
    ⟨L,K,fun t => ⟨hL (cl t),hK (cl t)⟩⟩,⟨_,hp,hl⟩⟩
  · intro t x
    have h₀ := h.positive.le.trans (h.bounds (cl t) x).1
    dsimp only [cirMovingMarketTransport]
    rw [(he.variance_bounds (cl t,x)).2,Real.sqrt_mul hrν.le,Real.sqrt_mul h₀]
    ring
  · intro z
    have h₁ := (he.variance_bounds (cl z.1,z.2)).1
    have h₂ := h.bounds (cl z.1) z.2
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₂.2 h₁.2
      ((by norm_num : (0:ℝ) ≤ 1/6).trans h₁.1)
      (h.positive.le.trans (h₂.1.trans h₂.2))) hrν.le

end DufetelleMath.MathematicalFinance
