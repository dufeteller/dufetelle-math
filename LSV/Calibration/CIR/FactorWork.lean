/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.VerticalParts

/-!
# Vertical Fisher energy and the factor work in Sections 5.2 and 6.1
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (w : Inputs ι) (B : Barrier A.P A.U)

open Mode.Growth (const weight)

def fisher (y : ℝ) := y*A.U.mode.w y*A.g w B y^2
def I := A.avg w (A.fisher w B)

def factorTerm (y : ℝ) := A.P.generator y (A.testY w B y) (A.testYY w B y)

def factorWork := A.avg w (A.factorTerm w B)

theorem I_nonneg : 0 ≤ A.I w B := A.avg_nonneg w fun _ hy =>
  mul_nonneg (mul_pos hy (A.U.mode.bounds hy).1).le (sq_nonneg _)

variable (hp : B.Polynomial)
include hp

theorem fisher_growth : A.U.mode.Growth (A.fisher w B) :=
  (Mode.Growth.id.mul weight).mul (A.g_growth w B hp).sq

theorem factorTerm_growth : A.U.mode.Growth (A.factorTerm w B) :=
  (((const A.P.κ).mul ((const A.P.θ).sub Mode.Growth.id)).mul (A.testY_growth w B hp)).add
    ((((const (A.P.σ^2)).mul Mode.Growth.id).div_const 2).mul (A.testYY_growth w B hp))

theorem score_mean : A.avg w (fun y => y*A.g w B y) = -A.P.ν := by
  have he := A.vertical_parts w B hp (const 1) (const 0) (fun y _ => hasDerivAt_const _ _)
  simp only [mul_one,mul_zero,add_zero] at he
  rw [A.avg_add w (const _) (Mode.Growth.id.mul (A.g_growth w B hp)),avg_const] at he
  linarith

theorem weight_score : A.avg w (fun y => y*A.U.mode.w y*A.g w B y) =
    -(A.P.ν*(A.slice w).L + A.avg w (fun y => y*A.U.mode.first y)) := by
  have he := A.vertical_parts w B hp weight A.U.mode.first_growth (fun y hy => A.U.mode.derivative hy)
  have hw : A.avg w A.U.mode.w = (A.slice w).L := by
    refine Eq.trans ?_ (A.slice w).mean_weight
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have hi := (Mode.Growth.id.mul weight).mul (A.g_growth w B hp)
  have heq : A.avg w (fun y => A.P.ν*A.U.mode.w y + y*A.U.mode.w y*A.g w B y +
      y*A.U.mode.first y) = 0 := by
    refine Eq.trans (A.avg_congr w ?_) he
    intro y _
    ring
  rw [A.avg_add w (((const A.P.ν).mul weight).add hi) (Mode.Growth.id.mul A.U.mode.first_growth),
    A.avg_add w ((const _).mul weight) hi,avg_const_mul,hw] at heq
  linarith

theorem factor_parts :
    A.factorWork w B = -(A.P.σ^2/2)*A.avg w (fun y => y*A.g w B y*A.testY w B y) -
      A.P.κ*A.avg w (fun y => y*A.testY w B y) := by
  have hy := A.testY_growth w B hp
  have hyy := A.testYY_growth w B hp
  have hg := A.g_growth w B hp
  have he := A.vertical_parts w B hp hy hyy (fun _ hz => A.test_dyy w B hz)
  have hc := (Mode.Growth.id.mul hg).mul hy
  have hd := Mode.Growth.id.mul hy
  have h₀ : A.avg w (fun y => A.factorTerm w B y + A.P.σ^2/2*(y*A.g w B y*A.testY w B y) +
      A.P.κ*(y*A.testY w B y)) = 0 := by
    refine Eq.trans (b := A.avg w (fun y => A.P.σ^2/2*
      ((A.P.ν+y*A.g w B y)*A.testY w B y + y*A.testYY w B y))) (A.avg_congr w ?_) ?_
    · intro y _
      rw [factorTerm,Parameters.generator,Parameters.drift]
      linear_combination -(A.testY w B y) * A.P.index
    rw [avg_const_mul,he,mul_zero]
  rw [A.avg_add w ((A.factorTerm_growth w B hp).add ((const _).mul hc)) ((const _).mul hd),
    A.avg_add w (A.factorTerm_growth w B hp) ((const _).mul hc),avg_const_mul,avg_const_mul] at h₀
  unfold factorWork
  linarith

theorem plain_factor (hw : A.U.mode = .plain) :
    A.factorWork w B = -(A.P.σ^2/2)*A.I w B + A.P.κ*A.P.ν := by
  have hy (y : ℝ) (hz : 0 < y) : A.testY w B y = A.g w B y := by
    rw [A.testY_eq w B hz,hw,Mode.w,Mode.first,one_mul,zero_mul,add_zero]
  have hi : A.avg w (fun y => y*A.g w B y*A.testY w B y) = A.I w B := by
    apply A.avg_congr
    intro y hz
    rw [hy y hz,fisher,hw,Mode.w]
    ring
  have hh : A.avg w (fun y => y*A.testY w B y) = -A.P.ν := by
    refine Eq.trans (A.avg_congr w ?_) (A.score_mean w B hp)
    intro y hz
    rw [hy y hz]
  rw [A.factor_parts w B hp,hi,hh]
  ring

end Stage

end
end LSV.Calibration.CIR
