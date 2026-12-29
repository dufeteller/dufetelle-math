/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLinearFamily

/-! Scalar data giving a linear family of frozen increments at every parameter. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T C : ℝ}
local notation "Θ" => Icc (0:ℝ) T

/-- Scalar regularity needed to form the two independent slots of the
market perturbation before applying any smallness condition. -/
structure IsCIRMovingScalarData (f : E → Θ × ℝ → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  linear : ∀ t x, ∃ l : E →L[ℝ] ℝ, ∀ z, l z = f z (t,x)
  smooth : ∀ z t, ContDiff ℝ 1 (fun x => f z (t,x))
  price : ∀ z x, Continuous (fun t => f z (t,x))
  slope : ∀ z x, Continuous (fun t => deriv (fun v => f z (t,v)) x)
  bound : ∀ z t x, |f z (t,x)| ≤ C * ‖z‖ ∧
    |deriv (fun v => f z (t,v)) x| ≤ C * ‖z‖

variable {f : E → Icc (0:ℝ) T × ℝ → ℝ}

noncomputable def IsCIRMovingScalarData.increments (h : IsCIRMovingScalarData f C)
    (z : E × E) (t : Θ) : CIRMovingIncrementAt (C * ‖z‖) where
  p := fun x => f z.1 (t,x)
  q := fun x => f z.2 (t,x)
  hp := (h.smooth z.1 t).continuous.measurable
  hq := (h.smooth z.2 t).continuous.measurable
  hx := (h.smooth z.1 t).continuous_deriv_one.measurable
  p_bound := fun x => (h.bound z.1 t x).1.trans
    (mul_le_mul_of_nonneg_left (norm_fst_le z) h.nonneg)
  q_bound := fun x => (h.bound z.2 t x).1.trans
    (mul_le_mul_of_nonneg_left (norm_snd_le z) h.nonneg)
  x_bound := fun x => (h.bound z.1 t x).2.trans
    (mul_le_mul_of_nonneg_left (norm_fst_le z) h.nonneg)

theorem IsCIRMovingScalarData.family (h : IsCIRMovingScalarData f C) :
    IsCIRMovingLinearFamily (C:=C) h.increments := by
  have he (t : Θ) (x y : E) (r v : ℝ) : f (x+r • y) (t,v) = f x (t,v) + r * f y (t,v) := by
    obtain ⟨l,hl⟩ := h.linear t v
    rw [← hl,← hl,← hl,map_add,map_smul,smul_eq_mul]
  exact isCIRMovingLinearFamily_of_price h.increments
    (fun z => ⟨h.price z.1,h.slope z.1,h.price z.2⟩)
    (fun z t => (h.smooth z.1 t).differentiable one_ne_zero)
    (fun t x y r v => he t x.1 y.1 r v) (fun t x y r v => he t x.2 y.2 r v)

end DufetelleMath.MathematicalFinance
