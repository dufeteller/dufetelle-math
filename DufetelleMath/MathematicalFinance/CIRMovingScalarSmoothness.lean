/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingScalarCoefficients

/-! Control first derivatives and time sections by the low order spatial bounds alone. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι Θ : Type*} [MetricSpace Θ] {n : ℕ} {f g : ι → Θ → ℝ → ℝ}
local notation "Dx[" u "]" => fun (i : ι) (t : Θ) => deriv ((u) i t)

theorem HasCIRPriceDerivatives.time (h : HasCIRPriceDerivatives n f) (i : ι) (x : ℝ) :
    Continuous (fun t => f i t x) :=
  (hasCIRPriceDerivatives_zero_iff.mp (h.of_le (Nat.zero_le n))).choose_spec.2.1 i x

theorem HasCIRPriceDerivatives.space (h : HasCIRPriceDerivatives n f) (i : ι) (t : Θ) :
    Continuous (f i t) := by
  obtain ⟨C,hC,_,_,hl⟩ := hasCIRPriceDerivatives_zero_iff.mp (h.of_le (Nat.zero_le n))
  have hL : LipschitzWith ⟨C,hC⟩ (f i t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,Real.dist_eq]
    exact hl i t x y
  exact hL.continuous

theorem HasCIRPriceDerivatives.smooth (h : HasCIRPriceDerivatives (n+1) f) (i : ι) (t : Θ) :
    ContDiff ℝ 1 (f i t) :=
  contDiff_one_iff_deriv.mpr ⟨h.differentiable i t,h.priceDeriv.space i t⟩

theorem HasCIRPriceDerivatives.boundFirst (h : HasCIRPriceDerivatives 1 f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i t x, |f i t x| + |deriv (f i t) x| ≤ B := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C+C,add_nonneg hC hC,fun i t x => add_le_add ?_ ?_⟩
  · simpa only [Real.norm_eq_abs,iteratedDeriv_zero] using (h i).bounded 0 (by decide) t x
  · simpa only [Real.norm_eq_abs,iteratedDeriv_one] using (h i).bounded 1 le_rfl t x

theorem HasCIRPriceDerivatives.time_comp {Θ' : Type*} [MetricSpace Θ']
    (h : HasCIRPriceDerivatives n f) {e : Θ' → Θ} (he : Continuous e) :
    HasCIRPriceDerivatives n (fun i t => f i (e t)) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i => ⟨fun k hk x => ((h i).continuous k hk x).comp he,
    fun k hk t => (h i).bounded k hk (e t),fun k hk t => (h i).differentiable k hk (e t),
    fun k hk t => (h i).lipschitz k hk (e t)⟩⟩

end DufetelleMath.MathematicalFinance
