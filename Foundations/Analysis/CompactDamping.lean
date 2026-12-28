/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DampedObservation
import Foundations.Analysis.BoundedBochnerTimePath
import Foundations.Analysis.BoundedBochnerOperatorFamily

/-! Compact time paths of test operators and bounded damping. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T : ℝ} (hT : 0 ≤ T)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT

theorem integrable_compactDamping (P : V →L[ℝ] W)
    (D : Θ → V →L[ℝ] V) (b : Θ → ℝ) (hd : Continuous D) (hb : Continuous b)
    (u : Lp V 2 τ) :
    IntegrableOn (fun s => (-b (π₀ s)) • P (D (π₀ s) (u s))) (Ioc 0 T) := by
  let A : C(Θ,V →L[ℝ] W) :=
    ⟨fun t => (-b t) • P.comp (D t),hb.neg.smul ((continuous_const (y := P)).clm_comp hd)⟩
  let F := boundedBochnerTimePath hT A
  have he := lpTopOperatorFamily_ae F u
  apply ((Lp.memLp (lpTopOperatorFamily τ 2 F u)).integrable (by norm_num)).congr
  filter_upwards [he,boundedBochnerTimePath_ae hT A] with t ht ht'
  change F t = A (π₀ t) at ht'
  rw [ht,ht']
  rfl

theorem compactTest_lipschitz (S : V →L[ℝ] H) (D : Θ → V →L[ℝ] V)
    {K : ℝ} (hk : ∀ s t : Θ, ‖D s-D t‖ ≤ K*‖(s:ℝ)-(t:ℝ)‖) (v : V) :
    ∃ B : ℝ, ∀ s ∈ Θ, ∀ t ∈ Θ,
      ‖S (D (π₀ s) v) - S (D (π₀ t) v)‖ ≤ B*‖s-t‖ := by
  refine ⟨‖S‖ * K * ‖v‖,fun s hs t ht => ?_⟩
  rw [projIcc_of_mem hT hs,projIcc_of_mem hT ht,← map_sub,← sub_apply]
  refine (S.le_opNorm _).trans ?_
  have hi := (D ⟨s,hs⟩ - D ⟨t,ht⟩).le_of_opNorm_le (hk _ _) v
  exact (mul_le_mul_of_nonneg_left hi (norm_nonneg S)).trans_eq (by ring)

end DufetelleMath.Analysis
