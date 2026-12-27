/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedBochnerOperatorFamily
import Foundations.Analysis.ZeroTraceEvolutionOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Essential-norm parameter dependence of the zero-trace evolution operator. -/

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (X →L[ℝ] ℝ)
local notation "S" => ↥(Lp (X →L[ℝ] Y) ⊤ τ)
local notation "B" => ↥(Lp Y 2 τ)
local notation "U" => ↥(Lp X 2 τ)

/-- The spatial part of the zero-trace evolution depends boundedly and
linearly on the essentially bounded spatial form class. -/
noncomputable def zeroTraceEvolutionSpatialClassMap (J : X →L[ℝ] Y) :
    S →L[ℝ] zeroTraceTimeGraph (μ := τ) J 0 →L[ℝ] B :=
  let G := zeroTraceTimeGraph (μ := τ) J 0
  let P := (ContinuousLinearMap.fst ℝ U B).comp G.subtypeL
  ((ContinuousLinearMap.compL ℝ G U B).flip P).comp (lpTopOperatorFamily τ 2)

/-- Represent the evolution as an affine function of the coefficient class. -/
noncomputable def zeroTraceEvolutionOfClass (J : X →L[ℝ] Y) (A : S) :
    zeroTraceTimeGraph (μ := τ) J 0 →L[ℝ] B :=
  (ContinuousLinearMap.snd ℝ U B).comp (zeroTraceTimeGraph (μ := τ) J 0).subtypeL+
    zeroTraceEvolutionSpatialClassMap J A

/-- A form representative gives the original zero-trace evolution operator. -/
theorem zeroTraceEvolutionOfClass_eq (J : X →L[ℝ] Y) (a : S) (A : ℝ → X →L[ℝ] Y)
    (hA : AEStronglyMeasurable A τ) (C : ℝ≥0) (hC : ∀ᵐ t ∂τ, ‖A t‖ ≤ C) (h : a =ᵐ[τ] A) :
    zeroTraceEvolutionOfClass J a = zeroTraceEvolutionOperator J A hA C hC := by
  have he := lpTopOperatorFamily_eq_of_ae (p := 2) a A hA C hC h
  ext u : 1
  change u.val.2+lpTopOperatorFamily τ 2 a u.val.1 = u.val.2+lpOperatorFamily A hA C hC u.val.1
  rw [he]

/-- A smooth bounded form path gives a smooth evolution operator in the
operator norm from the full time graph to the dual Bochner space. -/
theorem contDiffAt_zeroTraceEvolutionOfClass {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : X →L[ℝ] Y) {a : P → S} {d : P} {n : ℕ∞ω} (h : ContDiffAt ℝ n a d) :
    ContDiffAt ℝ n (fun x => zeroTraceEvolutionOfClass J (a x)) d := by
  let G := zeroTraceTimeGraph (μ := τ) J 0
  let W := (G →L[ℝ] B)
  let N : NormedAddCommGroup W := @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ G B
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance
  let E := zeroTraceEvolutionSpatialClassMap (T := T) J
  let C : W := (ContinuousLinearMap.snd ℝ U B).comp (zeroTraceTimeGraph (μ := τ) J 0).subtypeL
  have hE₀ := @ContinuousLinearMap.contDiff ℝ S W _ _ _ N _ n E
  have hE : ContDiffAt ℝ n (fun x => E (a x)) d :=
    @ContDiffAt.fun_comp ℝ P S W _ _ _ _ _ N _ a E n d hE₀.contDiffAt h
  have hC : ContDiffAt ℝ n (fun _ : P => C) d := contDiffAt_const
  change ContDiffAt ℝ n (fun x => C+E (a x)) d
  exact @ContDiffAt.add ℝ _ P _ _ W N _ d n _ _ hC hE

end DufetelleMath.Analysis
