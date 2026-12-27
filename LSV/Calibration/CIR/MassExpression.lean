/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ManyCalibration
import LSV.Calibration.CIR.LocalisedSourceBudget

/-!
# Expressions in logarithmic mass ratios and their scaled differentials
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Truncated
open scoped ContDiff
variable {ι : Type} [Fintype ι] {p q : ι → ℝ} {a b : ι → ℝ}


/-- The constant shift in a logarithm is used for the moving cutoffs. -/
inductive Expr (ι : Type)
  | const (x : ℝ)
  | ratio (i k : ι) (shift : ℝ)
  | minus (u w : Expr ι)
  | plus (u w : Expr ι)
  | times (u w : Expr ι)
  | apply (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (u : Expr ι)

namespace Expr
variable (u : Expr ι) (j : ι) (v : ι → ℝ)

def eval : Expr ι → (ι → ℝ) → ℝ
  | const x, _ => x
  | ratio i k c, p => log (p i)-log (p k)-c
  | minus u w, p => u.eval p-w.eval p
  | plus u w, p => u.eval p+w.eval p
  | times u w, p => u.eval p*w.eval p
  | apply f _ u, p => f (u.eval p)

def test (f : ι → Test) : Expr ι → Test
  | const x => Test.constant x
  | ratio i k c => ((f i).sub (f k)).sub (Test.constant c)
  | minus u w => (u.test f).sub (w.test f)
  | plus u w => (u.test f).plus (w.test f)
  | times u w => (u.test f).mul (w.test f)
  | apply g hg u => (u.test f).apply g hg

def unitRatio (i : ι) := times (const (v i)) (apply Real.exp Real.contDiff_exp (ratio j i 0))

/-- The derivative in direction v multiplied by the mass at j. -/
def scaled : Expr ι → Expr ι
  | const _ => const 0
  | ratio i k _ => (unitRatio j v i).minus (unitRatio j v k)
  | minus u w => (scaled u).minus (scaled w)
  | plus u w => (scaled u).plus (scaled w)
  | times u w => ((scaled u).times w).plus (u.times (scaled w))
  | apply f hf u => (apply (deriv f) hf.deriv' u).times (scaled u)

def mass (p : ι → ℝ) := p j * u.eval p
def variation := ((const (v j)).times u).plus (u.scaled j v)

omit [Fintype ι] in
theorem measurable : Measurable u.eval := by
  induction u with
  | const x => exact measurable_const
  | ratio i k c => exact (((measurable_pi_apply i).log).sub
      (measurable_pi_apply k).log).sub measurable_const
  | minus _ _ h g => exact h.sub g
  | plus _ _ h g => exact h.add g
  | times _ _ h g => exact h.mul g
  | apply f hf _ h => exact hf.continuous.measurable.comp h

theorem smooth (ha : ∀ i, 0 < a i) : ContDiffOn ℝ 1 u.eval (Icc a b) := by
  have he (i : ι) : ContDiffOn ℝ 1 (fun p : ι → ℝ => log (p i)) (Icc a b) :=
    (contDiff_apply ℝ ℝ i).contDiffOn.log fun p hp => ((ha i).trans_le (hp.1 i)).ne'
  induction u with
  | const x => exact contDiffOn_const
  | ratio i k c => exact ((he i).sub (he k)).sub contDiffOn_const
  | minus _ _ h g => exact h.sub g
  | plus _ _ h g => exact h.add g
  | times _ _ h g => exact h.mul g
  | apply f hf _ h => exact (hf.of_le (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contDiffOn h

end Expr

end Truncated
end
end LSV.Calibration.CIR
