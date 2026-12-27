/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRObservedSourceBranch

/-! Separate the projected rank, pure increment and product in the actual inverse input. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {X Z Y Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : PointwiseBanachAlgebraData Z Ω) (p k : X →L[ℝ] Z)
    (S : (Z × Z) →L[ℝ] Y) (B : (Z × Z) →L[ℝ] X →L[ℝ] Y) (T : Y →L[ℝ] X)

local notation "A" => PointwiseBanachAlgebra D
local notation "P" => (PointwiseBanachAlgebra.ofBaseCLM D).comp p
local notation "Q" => (PointwiseBanachAlgebra.ofBaseCLM D).comp k
local notation "J" => (PointwiseBanachAlgebra.toBaseCLM D).prodMap (PointwiseBanachAlgebra.toBaseCLM D)

/-- Scalar data entering the rank part, in the unscaled scalar graph. -/
noncomputable def cirRankData (z m : Z) : Z × Z :=
  ((1 : ℝ) • m + (-1 : ℝ) • z,(1/2 : ℝ) • m + (-(1/2) : ℝ) • z)

private theorem variation_to_rank (x : X) :
    -(J (cirPriceVariation (P x - Q x))) = cirRankData (p x) (k x) := by
  let R := PointwiseBanachAlgebra.toBaseCLM D
  have he : R (P x - Q x) = p x - k x := by rw [map_sub]; rfl
  apply Prod.ext
  · change -R (P x - Q x) = (1 : ℝ) • k x + (-1 : ℝ) • p x
    rw [he,one_smul,neg_smul,one_smul,neg_sub,sub_eq_add_neg]
  · change -R ((1/2 : ℝ) • (P x - Q x)) = (1/2 : ℝ) • k x + (-(1/2) : ℝ) • p x
    rw [map_smul,he,smul_sub,neg_sub,neg_smul,sub_eq_add_neg]

/-- With the positive variational convention for T, the load is minus
the sum of the reference defect, the increment on the unit state, the
increment on the perturbation and the rank pair. -/
theorem isCIRSourceFixedPoint_neg_decomposed (F : Y) (h : A) (x : X) :
    IsCIRSourceFixedPoint D p k S B (-T) F h x ↔
      ∃ v : A × A, IsCIRPositivePair D P Q h x v ∧
        x = T (-(F + (S (J v) + B (J v) x) + S (cirRankData (p x) (k x)))) := by
  rw [isCIRSourceFixedPoint_neg_iff]
  apply exists_congr
  intro v
  have e := variation_to_rank D p k x
  rw [map_sub,map_sub,← e,map_neg S]
  have eq (a b c d : Y) : a + (b-c) + d = a + (b+d) + -c := by abel
  rw [eq]

end DufetelleMath.MathematicalFinance.BanachLSV
