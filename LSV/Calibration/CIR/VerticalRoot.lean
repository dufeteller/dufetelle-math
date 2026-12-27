/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorSlope

/-!
# Classical derivative and Fisher cost of the root relative to the CIR speed weight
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


def verticalRoot (y : ℝ) := √((A.slice w).u y / y^(A.P.ν-1))

def verticalGradient (y : ℝ) := A.verticalRoot w y * A.g w B y / 2

theorem verticalRoot_eq {y : ℝ} (hy : 0 < y) :
    A.verticalRoot w y = √(A.slice w).L * exp (A.logRatio w y/2) := by
  have hp := (A.slice w).u_pos hy
  have hl := (A.slice w).L_pos
  rw [exp_half,logRatio,exp_log (by positivity),← sqrt_mul hl.le,verticalRoot]
  congr 1
  field_simp

theorem verticalRoot_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (A.verticalRoot w) (A.verticalGradient w B y) y := by
  have he : A.verticalRoot w =ᶠ[𝓝 y] fun z => √(A.slice w).L * exp (A.logRatio w z/2) := by
    filter_upwards [lt_mem_nhds hy] with z hz
    exact A.verticalRoot_eq w hz
  have hd := ((A.logRatio_dy w B hy).div_const 2).exp.const_mul (√(A.slice w).L)
  convert hd.congr_of_eventuallyEq he using 1
  rw [verticalGradient,A.verticalRoot_eq w hy]
  ring

theorem verticalGradient_measurable (hp : B.Polynomial) :
    Measurable (fun z : Inputs ι × ℝ => A.verticalGradient z.1 B z.2) := by
  have hw : Measurable (fun z : Inputs ι × ℝ => A.U.mode.w z.2) :=
    A.U.mode.measurable.comp measurable_snd
  have hy : Measurable (fun z : Inputs ι × ℝ => A.testY z.1 B z.2) :=
    ((jet_joint (V5.dy ∘ A.test)).measurable.sub (hp.first.measurable.comp measurable_snd)).div
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))
  have hg : Measurable (fun z : Inputs ι × ℝ => A.g z.1 B z.2) :=
    (hy.sub ((A.U.mode.first_growth.measurable.comp measurable_snd).mul
      A.logRatio_measurable)).div hw
  exact (((A.u_measurable.div (measurable_snd.pow_const _)).sqrt).mul hg).div_const _

def verticalEnergy (y : ℝ) :=
  4*(A.U.mode.w y*y^A.P.ν)*A.verticalGradient w B y^2

theorem verticalEnergy_eq {y : ℝ} (hy : 0 < y) :
    A.verticalEnergy w B y = (A.slice w).u y*A.fisher w B y := by
  have hu := (A.slice w).u_pos hy
  rw [verticalEnergy,verticalGradient,div_pow,mul_pow,verticalRoot,
    sq_sqrt (by positivity),rpow_sub_one hy.ne',fisher]
  field_simp
  ring

theorem verticalEnergy_integral (hp : B.Polynomial) :
    Integrable (A.verticalEnergy w B) ray ∧ (∫ y, A.verticalEnergy w B y ∂ray) = A.I w B := by
  have he : A.verticalEnergy w B =ᵐ[ray] fun y => (A.slice w).u y*A.fisher w B y :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => A.verticalEnergy_eq w B hy
  exact ⟨((A.fisher_growth w B hp).integrable w).congr he.symm,integral_congr_ae he⟩

end Stage

end
end LSV.Calibration.CIR
