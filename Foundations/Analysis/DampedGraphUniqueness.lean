/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.CompactDamping

/-! Identification of a prescribed marginal by the nonnegative
damping equation satisfied by the observation error. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ}
  (hT : 0 ≤ T) (S : V →L[ℝ] H)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "G" => zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0
local notation "π₀" => projIcc 0 T hT

theorem zeroTrace_eq_zero_of_damping (hS : Function.Injective S)
    (b : Θ → ℝ) (hb : Continuous b) (hpos : ∀ t, 0 ≤ b t)
    (g : G) (hg : ∀ᵐ t ∂τ, ∀ v, g.val.2 t v + b (π₀ t) * ⟪g.val.1 t,v⟫_ℝ = 0) :
    g = 0 := by
  rcases hT.eq_or_lt with h | ht
  · have hm : τ = 0 := by rw [← h,Ioc_self,Measure.restrict_empty]
    refine Subtype.ext (Prod.ext (Lp.ext ?_) (Lp.ext ?_)) <;> simp [Filter.EventuallyEq,hm]
  have hx : ∀ᵐ t ∂τ, g.val.1 t = 0 := by
    let I := ContinuousLinearMap.id ℝ V
    refine zeroTrace_damped_observation S S ht hS g (fun v _ => v) g.val.1 (fun t => b (π₀ t))
      (ae_of_all _ fun t => hpos _) (integrable_compactDamping hT I (fun _ => I) b
        continuous_const hb g.val.1) (ae_of_all _ fun _ _ => rfl) (fun _ => continuousOn_const)
        (fun v => ⟨0,fun _ _ _ _ => by simp⟩) ?_
    intro v
    filter_upwards [hg] with t h
    have e : ⟪(-b (π₀ t)) • g.val.1 t,v⟫_ℝ - g.val.2 t v = 0 := by
      rw [real_inner_smul_left,neg_mul]
      linarith only [h v]
    rw [e]
    exact hasDerivAt_const _ _
  have hx' : g.val.1 = 0 := Lp.ext (Filter.EventuallyEq.trans hx (Lp.coeFn_zero V 2 τ).symm)
  have hy : g.val.2 = 0 := by
    apply Lp.ext
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ 2 τ).symm
    filter_upwards [hg,hx] with t h he
    ext v
    simpa only [he,inner_zero_left,mul_zero,add_zero,Pi.zero_apply,zero_apply] using h v
  exact Subtype.ext (Prod.ext hx' hy)

theorem zeroTrace_damping_unique (hS : Function.Injective S)
    (b : Θ → ℝ) (hb : Continuous b) (hpos : ∀ t, 0 ≤ b t)
    (g w : G) (hg : ∀ᵐ t ∂τ, ∀ v, g.val.2 t v + b (π₀ t) * ⟪g.val.1 t,v⟫_ℝ =
      w.val.2 t v + b (π₀ t) * ⟪w.val.1 t,v⟫_ℝ) : g = w := by
  apply sub_eq_zero.mp
  apply zeroTrace_eq_zero_of_damping hT S hS b hb hpos
  filter_upwards [hg,Lp.coeFn_sub g.val.1 w.val.1,Lp.coeFn_sub g.val.2 w.val.2] with t h h₁ h₂
  intro v
  change (g.val.2 - w.val.2 : Lp (V →L[ℝ] ℝ) 2 τ) t v +
    b (π₀ t) * ⟪(g.val.1 - w.val.1 : Lp V 2 τ) t,v⟫_ℝ = 0
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,sub_apply,inner_sub_left,mul_sub,sub_add_sub_comm,sub_eq_zero]
  exact h v

section Subspace
variable (W : Submodule ℝ V) [CompleteSpace W] (J : W →L[ℝ] W →L[ℝ] ℝ)
local notation "G₀" => zeroTraceTimeGraph (μ := τ) (H := W) (E := W →L[ℝ] ℝ) J 0

def HasSubmoduleDampingUniqueness (b : Θ → ℝ) : Prop :=
  ∀ (g w : G₀), (∀ᵐ t ∂τ, ∀ v : W, g.val.2 t v + b (π₀ t) * ⟪g.val.1 t,v⟫_ℝ =
      w.val.2 t v + b (π₀ t) * ⟪w.val.1 t,v⟫_ℝ) → g = w

omit [CompleteSpace V] in
theorem submoduleDampingUniqueness (hS : Function.Injective (S.comp W.subtypeL))
    (hJ : ∀ u v : W, J u v = ⟪S u.val,S v.val⟫_ℝ)
    (b : Θ → ℝ) (hb : Continuous b) (hpos : ∀ t, 0 ≤ b t) :
    HasSubmoduleDampingUniqueness hT W J b := by
  have he : J = hilbertPivotMass (S.comp W.subtypeL) := by
    ext u v
    exact hJ u v
  subst J
  exact zeroTrace_damping_unique hT (S.comp W.subtypeL) hS b hb hpos

end Subspace
end DufetelleMath.Analysis
