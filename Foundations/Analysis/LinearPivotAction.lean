/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedPivotAction

/-! Bounded parameter dependence on the time spaces from weakly measurable spatial forms. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

open TopologicalSpace
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace V] [SeparableSpace V]
local notation "τ[" T "]" => volume.restrict (Ioc (0:ℝ) T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "Form" => (V →L[ℝ] Y)
local notation "B[" T "]" => ((Lp V 2 τ[T] : Type _) →L[ℝ] (Lp Y 2 τ[T] : Type _))

private theorem bundle_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : E → F) (R : E → F → Prop) (hU : ∀ x, R x (U x))
    (hadd : ∀ x y (r : ℝ), U (x+r • y) = U x + r • U y)
    (K : ℝ) (hnorm : ∀ x, ‖U x‖ ≤ K*‖x‖) : ∃ L : E →L[ℝ] F, ∀ x, R x (L x) := by
  let L : E →ₗ[ℝ] F :=
    { toFun := U
      map_add' := fun x y => by simpa only [one_smul] using hadd x y 1
      map_smul' := fun r y => by
        have h₀ : U 0 = 0 := by
          have h := hadd 0 0 1
          rw [one_smul,add_zero,one_smul] at h
          exact (add_left_cancel ((add_zero (U 0)).trans h)).symm
        simpa only [zero_add,h₀,RingHom.id_apply] using hadd 0 y r }
  exact ⟨L.mkContinuous K hnorm,hU⟩

/-- Bounded linear dependence of the spatial forms induces a bounded
linear map into the operators between the two Bochner spaces. -/
theorem exists_linearPivotAction (T : ℝ) (b : E → ℝ → Form)
    (hm : ∀ x v w, Measurable (fun t => b x t v w))
    (hl : ∀ t x y (r : ℝ), b (x+r • y) t = b x t + r • b y t)
    {K : ℝ} (hb : ∀ t x, ‖b x t‖ ≤ K*‖x‖) :
    ∃ L : E →L[ℝ] B[T], ∀ x, RepresentsPivotAction (L x) (b x) := by
  have he (x : E) : ∃ U : B[T], RepresentsPivotAction U (b x) :=
    exists_pivotAction_of_measurable (b x) (hm x) (ae_of_all _ fun t => hb t x)
  choose U hU using he
  have hadd (x y : E) (r : ℝ) : U (x+r • y) = U x + r • U y := by
    refine (hU _).unique ?_
    intro u
    change ∀ᵐ t ∂τ[T], (U x u + r • U y u : Lp Y 2 τ[T]) t = b (x+r • y) t (u t)
    filter_upwards [Lp.coeFn_add (U x u) (r • U y u),Lp.coeFn_smul r (U y u),
      hU x u,hU y u] with t hp hs hx hy
    rw [hp,Pi.add_apply,hs,Pi.smul_apply,hx,hy,hl]
    rfl
  have hnorm (x : E) : ‖U x‖ ≤ |K| * ‖x‖ :=
    (hU x).norm_le (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (ae_of_all _ fun t =>
      (hb t x).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)))
  exact bundle_linear U (fun x z => RepresentsPivotAction z (b x)) hU hadd |K| hnorm

end DufetelleMath.Analysis
