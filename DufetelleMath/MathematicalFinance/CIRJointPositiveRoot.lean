/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointDirectionClosure
import DufetelleMath.MathematicalFinance.CIRJointDirectionProduct
import Foundations.Analysis.AnalyticObservedRoot
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Positive square root of the joint variance multiplier, in the original jet space. -/

open Filter Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {s : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Pos" => {z : State | 0 < z.2}
local notation "J" => (cirJointVarianceDirections T s)
local notation "D" => (J : Type)
local notation "E" => ((J).topologicalClosure : Type)
local notation "I" => (Θ × State)
local notation "V" => cirJointVarianceValue

private noncomputable def jointInclusion : D →ₗᵢ[ℝ] E :=
  ⟨Submodule.inclusion (J).le_topologicalClosure,fun _ => rfl⟩

private theorem jointInclusion_dense : DenseRange (jointInclusion (T := T) (s := s)) := by
  let U : Set (lp (fun _ : Fin (s+2) × Θ × State => ℝ) ⊤) := J
  have h : U ⊆ closure U := subset_closure
  exact (denseRange_inclusion_iff h).mpr (Set.Subset.refl (closure U))

private noncomputable def jointEval (i : I) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun u : E => u.val (0,i)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : E →ₗ[ℝ] ℝ) 1
    (fun u => (lp.norm_apply_le_norm (by simp) u.val (0,i)).trans (one_mul ‖u‖).symm.le)

private theorem jointRange (p : D) (hp : ‖p‖ < 1) (u : E)
    (hu : ∀ i : I, 1 + jointEval i u = Real.sqrt (1 + jointEval i (jointInclusion p))) :
    ∃ q, jointInclusion (T := T) (s := s) q = u := by
  have hs (t : Θ) : ContDiffOn ℝ ∞ (fun z => u.val (0,t,z)) Pos := by
    have hc : ContDiffOn ℝ ∞ (fun z => 1 + V p t z) Pos :=
      contDiffOn_const.add (cirJointVarianceValue_smooth p t)
    have hz (z : State) (_ : z ∈ Pos) : 1 + V p t z ≠ 0 := by
      have h := (cirJointVarianceValue_bound p t z).trans_lt hp
      exact ne_of_gt (by linarith [(abs_lt.mp (show |V p t z| < 1 from h)).1])
    apply ((hc.sqrt hz).sub (contDiffOn_const (c := (1 : ℝ)))).congr
    intro z _
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (hu (t,z)))
  exact ⟨⟨u.val,mem_cirJointVarianceDirections_of_closure u hs⟩,rfl⟩

variable (T s)

/-- The analytic increment is exactly the positive root minus one, including
the zero extension to nonpositive factor values. -/
theorem exists_cirJointPositiveRoot :
    ∃ f : D → D, AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0 : D), ∀ t z, 1 + V (f p) t z = Real.sqrt (1 + V p t z) := by
  let L : D →ₗᵢ[ℝ] E := jointInclusion
  let P : I → E →L[ℝ] ℝ := jointEval
  have hb (i : I) (u : E) : ‖P i u‖ ≤ ‖u‖ := lp.norm_apply_le_norm (by simp) u.val (0,i)
  obtain ⟨f,ha,h₀,he⟩ := exists_analyticObservedRoot L jointInclusion_dense
    (cirJointDirectionProduct T s) P hb
    (fun i p q => cirJointDirectionProduct_value p q i.1 i.2) jointRange
  exact ⟨f,ha,h₀,he.mono fun _ h t z => h (t,z)⟩

end DufetelleMath.MathematicalFinance
