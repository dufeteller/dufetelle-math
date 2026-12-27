/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarBoundedEvaluation
import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimeProduct
import Foundations.Analysis.PointwiseUnitSeries

/-! The uniform CIR scalar time algebra and its normalized analytic coefficients. -/

open Filter MeasureTheory Set
open scoped ENNReal Ring

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 130000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable section

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Θ" => Icc (0 : ℝ) T
local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace
attribute [local instance] scalarUniformAmbientTower scalarUniformGroup scalarUniformNormedSpace scalarUniformModule

private def scalarPriceTimeOne : U := (exists_cirUniformScalarPriceTimeSpace_constant hT s 1).choose

private theorem scalarPriceEval_one : scalarPriceEval hT hs (scalarPriceTimeOne (s := s) hT) = 1 := by
  funext tx
  change scalarPriceRepresentative hT hs (scalarPriceTimeOne hT) tx.1 tx.2 = 1
  exact congrFun (scalarPriceRepresentative_eq_of_ae hT hs (scalarPriceTimeOne hT) tx.1 continuous_const
    ((exists_cirUniformScalarPriceTimeSpace_constant hT s 1).choose_spec.2 0 tx.1).symm) tx.2

private def scalarPriceTimeMul (u v : U) : U := (exists_cirUniformScalarPriceTimeSpace_mul hT hs u v).choose

private theorem scalarPriceEval_mul (u v : U) :
    scalarPriceEval hT hs (scalarPriceTimeMul hT hs u v) = scalarPriceEval hT hs u*scalarPriceEval hT hs v := by
  funext tx
  let t := tx.1
  change scalarPriceRepresentative hT hs (scalarPriceTimeMul hT hs u v) t tx.2 =
    scalarPriceRepresentative hT hs u t tx.2*scalarPriceRepresentative hT hs v t tx.2
  have hf := (scalarPriceRepresentative hT hs u t).continuous.mul (scalarPriceRepresentative hT hs v t).continuous
  have hu := scalarPriceRepresentative_ae hT hs u 0 t
  have hv := scalarPriceRepresentative_ae hT hs v 0 t
  have hm := (exists_cirUniformScalarPriceTimeSpace_mul hT hs u v).choose_spec.2 0 t
  exact congrFun (scalarPriceRepresentative_eq_of_ae hT hs (scalarPriceTimeMul hT hs u v) t hf
    ((hu.mul hv).trans hm.symm)) tx.2

/-- The complete scalar price algebra, renormed by the common scalar product bound. -/
def cirScalarPriceTimeAlgebraData :
    @PointwiseBanachAlgebraData U (Θ × ℝ)
      (scalarUniformGroup hT (s := s)) (scalarUniformNormedSpace hT (s := s)) where
  eval := scalarPriceEval hT hs
  inj := scalarPriceEval_injective hT hs
  one := scalarPriceTimeOne hT
  mul := scalarPriceTimeMul hT hs
  eval_one := scalarPriceEval_one hT hs
  eval_mul := scalarPriceEval_mul hT hs
  bound := ⟨max 1 (cirUniformScalarPriceProductBudget s),zero_le_one.trans (le_max_left _ _)⟩
  bound_one := by exact_mod_cast (le_max_left (1 : ℝ) (cirUniformScalarPriceProductBudget s))
  mul_bound u v := (exists_cirUniformScalarPriceTimeSpace_mul hT hs u v).choose_spec.1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)) (norm_nonneg v))

set_option backward.isDefEq.respectTransparency true

/-- The uniformly localized scalar algebra of the CIR price profiles. -/
abbrev CIRScalarPriceTimeAlgebra : Type :=
  @PointwiseBanachAlgebra U (Θ × ℝ) (scalarUniformGroup hT (s := s)) (scalarUniformNormedSpace hT (s := s))
    (@cirScalarPriceTimeAlgebraData T hT s hs)

/-- Scalar unit series with the physical evaluation at each time and price. -/
def HasCIRScalarUnitSeries : Prop :=
  @HasPointwiseUnitSeries U (Θ × ℝ)
    (scalarUniformGroup hT (s := s)) (scalarUniformNormedSpace hT (s := s))
    (@cirScalarPriceTimeAlgebraData T hT s hs)

/-- In the renormed mixed scalar space the unit expansions converge to the ordinary
reciprocal and positive square root at each time and log-price. -/
theorem cirScalarPriceTimeAlgebra_unit_series :
    @HasCIRScalarUnitSeries T hT s hs :=
  @hasPointwiseUnitSeries U (Θ × ℝ)
    (scalarUniformGroup hT (s := s)) (scalarUniformNormedSpace hT (s := s))
    (@cirScalarPriceTimeAlgebraData T hT s hs) (completeSpace_cirUniformScalarPriceTimeSpace hT s)
    ⟨⟨⟨0,le_rfl,hT⟩,0⟩⟩

end
end DufetelleMath.MathematicalFinance
