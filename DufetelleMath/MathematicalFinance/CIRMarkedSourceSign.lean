/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedSourceBranch
import DufetelleMath.MathematicalFinance.CIRSignedRankData

/-! Separation of the signed sources and the unperturbed rank projection. -/

open Filter Metric
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

open private variation_to_rank from DufetelleMath.MathematicalFinance.CIRSignedRankData

variable {X Z Y E Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : PointwiseBanachAlgebraData Z Ω) (p k : X →L[ℝ] Z)
    (S : (Z × Z) →L[ℝ] Y) (B : (Z × Z) →L[ℝ] X →L[ℝ] Y) (T : Y →L[ℝ] X)

local notation "A" => PointwiseBanachAlgebra D
local notation "P" => (PointwiseBanachAlgebra.ofBaseCLM D).comp p
local notation "Q" => (PointwiseBanachAlgebra.ofBaseCLM D).comp k
local notation "J" => (PointwiseBanachAlgebra.toBaseCLM D).prodMap (PointwiseBanachAlgebra.toBaseCLM D)
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)

variable (F : Y) (h : E →L[ℝ] (PointwiseBanachAlgebra D)) (G : E × (Z × Z) × X → Y) (m : E × X → Z)

local notation "mark[" w "]" => PointwiseBanachAlgebra.ofBaseCLM D (m w)
local notation "src[" e "," x "," v "]" => G (e,J (1+(v).1,1+(v).2),x)

/-- The extra term acts on the full scalar pair. Only the two reference
moments appear in the rank term already included in the inverse. -/
theorem IsCIRMarkedSourceState.signed {e : E} {x : X} {v : A × A}
    (hs : IsCIRMarkedSourceState D p k S B (-T) F h G m e x v) :
    x = T (-(F + (S (J v) + B (J v) x) + S (cirRankData (p x) (k x)) + src[e,x,v])) := by
  refine hs.2.trans ?_
  rw [neg_apply,← map_neg T]
  apply congrArg T
  apply congrArg Neg.neg
  rw [map_sub,map_sub,← variation_to_rank D p k x,map_neg S]
  abel

end DufetelleMath.MathematicalFinance.BanachLSV
