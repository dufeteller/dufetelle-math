/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Algebra.Basic

/-! Bounded measurable real representatives with pointwise products.
The pointwise norm keeps all time slices, even those of zero time measure. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.Analysis

/-- Bounded measurable fields before passage to any measure class. -/
noncomputable def boundedMeasurableFields (Ω : Type) [MeasurableSpace Ω] :
    Subalgebra ℝ (lp (fun _ : Ω => ℝ) ⊤) where
  carrier := {f | Measurable (fun i => f i)}
  add_mem' := fun {f g} hf hg => by
    change Measurable (fun i => f i) at hf
    change Measurable (fun i => g i) at hg
    exact hf.add hg
  mul_mem' := fun {f g} hf hg => by
    change Measurable (fun i => f i) at hf
    change Measurable (fun i => g i) at hg
    exact hf.mul hg
  zero_mem' := measurable_const
  one_mem' := measurable_const
  algebraMap_mem' := fun _ => measurable_const

variable {Ω : Type} [MeasurableSpace Ω]

local notation "F" => (boundedMeasurableFields Ω : Type)
local notation "B" => (lp (fun _ : Ω => ℝ) ⊤ : Type)

noncomputable local instance boundedFieldSeminormedRing : SeminormedRing F :=
  Subalgebra.seminormedRing (boundedMeasurableFields Ω)

noncomputable local instance boundedFieldRing : NormedRing F :=
  Subalgebra.normedRing (boundedMeasurableFields Ω)

noncomputable local instance boundedFieldAlgebra : NormedAlgebra ℝ F :=
  Subalgebra.toNormedAlgebra (boundedMeasurableFields Ω)

noncomputable local instance boundedFieldGroup : NormedAddCommGroup F :=
  (boundedMeasurableFields Ω).toSubmodule.normedAddCommGroup

noncomputable local instance boundedFieldSpace : NormedSpace ℝ F :=
  (boundedMeasurableFields Ω).toSubmodule.normedSpace

noncomputable def boundedFieldValue (f : F) (z : Ω) : ℝ := f.val z

theorem boundedFieldValue_measurable (f : F) : Measurable (boundedFieldValue f) := f.property

theorem norm_boundedFieldValue_le (f : F) (z : Ω) : ‖boundedFieldValue f z‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm (by simp) f.val z

theorem boundedField_ext {f g : F} (h : ∀ z, boundedFieldValue f z = boundedFieldValue g z) :
    f = g := Subtype.ext (Subtype.ext (funext h))

theorem exists_boundedField (f : Ω → ℝ) (hm : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z, ‖f z‖ ≤ C) :
    ∃ g : F, ‖g‖ ≤ C ∧ ∀ z, boundedFieldValue g z = f z := by
  let a : B := ⟨f,memℓp_infty ⟨C,by rintro _ ⟨i,rfl⟩; exact hb i⟩⟩
  exact ⟨⟨a,hm⟩,lp.norm_le_of_forall_le (f := a) hC hb,fun _ => rfl⟩

/-- Uniformly bounded linear evaluations with measurable paths define
a continuous linear map into the field algebra. -/
theorem exists_boundedFieldMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → Ω → ℝ) (hm : ∀ x, Measurable (f x))
    (hl : ∀ z, IsLinearMap ℝ (fun x => f x z)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x z, ‖f x z‖ ≤ C*‖x‖) :
    ∃ L : E →L[ℝ] F, ‖L‖ ≤ C ∧ ∀ x z, boundedFieldValue (L x) z = f x z := by
  choose g hg using fun x => exists_boundedField (f x) (hm x) (mul_nonneg hC (norm_nonneg _)) (hb x)
  let d : E →ₗ[ℝ] F :=
    { toFun := g
      map_add' := fun x y => boundedField_ext fun z =>
        ((hg (x+y)).2 z).trans (((hl z).map_add x y).trans
          (congrArg₂ (· + ·) ((hg x).2 z).symm ((hg y).2 z).symm))
      map_smul' := fun r x => boundedField_ext fun z =>
        ((hg (r • x)).2 z).trans (((hl z).map_smul r x).trans
          (congrArg (r • ·) ((hg x).2 z).symm)) }
  have hn : ∀ x, ‖d x‖ ≤ C*‖x‖ := fun x => (hg x).1
  exact ⟨d.mkContinuous C hn,ContinuousLinearMap.opNorm_le_bound _ hC hn,fun x => (hg x).2⟩

end DufetelleMath.Analysis
