/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossBound
import LSV.Calibration.CIR.FactorCorrection
import LSV.Calibration.CIR.EnergyIdentity

/-!
# Factor, mixed and price parts of the entropy generator in the energy balance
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

variable (D : Market) (m : ℕ) (B : Barrier A.P A.U) (z : A.Site D)

def mixedCoefficient :=
  D.ρ (z.1,z.2.2)*A.P.σ*√(D.a (z.1,z.2.2)/A.M (A.point D m z))

theorem production_split (hp : B.Polynomial) :
    let w := A.point D m z
    A.production D m B z =
      A.pricePart w.1 w.2.1 (D.a (z.1,z.2.2)) w.2.2 + A.factorWork w B +
      A.mixedCoefficient D m z*A.mixed w := by
  intro w
  let a := D.a (z.1,z.2.2)
  let r := A.mixedCoefficient D m z
  let S := A.slice w
  let f y := S.u y * A.priceTerm w.1 w.2.1 a w.2.2 y
  let g y := S.u y * A.factorTerm w B y
  let h y := S.u y * (y*A.testXY w y)
  have he : (fun y => S.u y * A.entropyAction D m B z y) =
      fun y => f y + g y + r*h y := by
    funext y
    dsimp only [f,g,h,a,r,priceTerm,entropyAction,factorTerm,mixedCoefficient,w,point]
    ring
  obtain ⟨hf,hh⟩ := A.priceTerm_integral w.1 w.2.1 a w.2.2
  have hg : Integrable g ray := (A.factorTerm_growth w B hp).integrable w
  have hi : Integrable h ray := (Mode.Growth.id.mul (A.testXY_growth w)).integrable w
  have hf' : Integrable f ray := hf
  change (∫ y, S.u y * A.entropyAction D m B z y ∂ray) = _
  rw [he,integral_add (hf'.fun_add hg) (hi.const_mul r),integral_add hf' hg,
    integral_const_mul]
  change (∫ y, f y ∂ray) + A.factorWork w B + r*A.mixed w =
    A.pricePart w.1 w.2.1 a w.2.2 + A.factorWork w B + r*A.mixed w
  exact congrArg (fun u => u + A.factorWork w B + r*A.mixed w) hh

theorem weighted_production (hp : B.Polynomial) :
    let w := A.point D m z
    A.production D m B z = A.pricePart w.1 w.2.1 (D.a (z.1,z.2.2)) w.2.2 +
      (-(A.P.σ^2/2)*A.I w B + A.P.σ^2/2*A.avg w (A.correction w) +
        A.P.κ*A.edgeMass w - A.P.κ*A.avg w (fun y => y*A.U.mode.first y*A.logRatio w y)) -
      A.mixedCoefficient D m z*(A.cross w B + A.bias w*A.edgeMass w) := by
  intro w
  rw [A.production_split D m B z hp,A.factor_formula _ B hp,A.mixed_formula _ B hp,
    mul_neg,← sub_eq_add_neg]
  rfl

theorem plain_production (hp : B.Polynomial) (hw : A.U.mode = .plain) :
    let w := A.point D m z
    let C := A.horizontal w.1 w.2.1
    A.production D m B z = A.pricePart w.1 w.2.1 (D.a (z.1,z.2.2)) w.2.2 +
      (-(A.P.σ^2/2)*A.I w B + A.P.κ*A.P.ν) -
      A.mixedCoefficient D m z*(A.cross w B - A.P.ν*C.logM w.2.2) := by
  intro w C
  rw [A.production_split D m B z hp,A.plain_factor _ B hp hw,A.mixed_formula _ B hp,
    A.bias_plain _ hw,A.edgeMass_plain _ hw]
  dsimp only [C,w]
  ring

end Stage

end
end LSV.Calibration.CIR
