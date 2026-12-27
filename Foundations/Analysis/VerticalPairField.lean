/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedBochnerPair

/-! Identification of a vertical Bochner source by its almost everywhere values. -/

open Filter MeasureTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {τ : Measure ℝ}

local notation "H" => (Lp ℝ 2 μ : Type)
local notation "W" => (Lp (H × H) 2 τ : Type)
local notation "A" => (ℝ → Ω → ℝ)

/-- The horizontal field vanishes and the vertical field has the prescribed values.
The representatives need not depend linearly on their underlying classes. -/
def HasVerticalPairField (f : W) (a : A) : Prop :=
  ∀ᵐ t ∂τ, (f t).1 = 0 ∧ (f t).2 =ᵐ[μ] a t

namespace HasVerticalPairField

variable {f g : Lp (Lp ℝ 2 μ × Lp ℝ 2 μ) 2 τ} {a b : ℝ → Ω → ℝ}

theorem of_pair {v : Lp H 2 τ} (h : ∀ᵐ t ∂τ, v t =ᵐ[μ] a t) :
    HasVerticalPairField (bochnerPair (0 : Lp H 2 τ) v) a := by
  filter_upwards [bochnerPair_ae (0 : Lp H 2 τ) v,Lp.coeFn_zero H 2 τ,h] with t ht hz hv
  rw [ht]
  exact ⟨hz,hv⟩

theorem unique (hf : HasVerticalPairField f a) (hg : HasVerticalPairField g a) : f = g := by
  apply Lp.ext
  exact (hf.and hg).mono fun _ ht => Prod.ext (ht.1.1.trans ht.2.1.symm)
    (Lp.ext (ht.1.2.trans ht.2.2.symm))

theorem congr (hf : HasVerticalPairField f a) (h : ∀ᵐ t ∂τ, a t =ᵐ[μ] b t) :
    HasVerticalPairField f b :=
  (hf.and h).mono fun _ ht => ⟨ht.1.1,ht.1.2.trans ht.2⟩

theorem add (hf : HasVerticalPairField f a) (hg : HasVerticalPairField g b) :
    HasVerticalPairField (f+g) (a+b) := by
  filter_upwards [Lp.coeFn_add f g,hf,hg] with t ht hu hv
  rw [ht,Pi.add_apply,Prod.fst_add,Prod.snd_add,hu.1,hv.1,add_zero]
  exact ⟨rfl,(Lp.coeFn_add _ _).trans (hu.2.add hv.2)⟩

theorem sub (hf : HasVerticalPairField f a) (hg : HasVerticalPairField g b) :
    HasVerticalPairField (f-g) (a-b) := by
  filter_upwards [Lp.coeFn_sub f g,hf,hg] with t ht hu hv
  rw [ht,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,hu.1,hv.1,sub_zero]
  exact ⟨rfl,(Lp.coeFn_sub _ _).trans (hu.2.sub hv.2)⟩

theorem smul (hf : HasVerticalPairField f a) (c : ℝ) :
    HasVerticalPairField (c • f) (c • a) := by
  filter_upwards [Lp.coeFn_smul c f,hf] with t ht hu
  rw [ht,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,hu.1,smul_zero]
  refine ⟨rfl,(Lp.coeFn_smul c _).trans ?_⟩
  exact hu.2.mono fun _ hz => congrArg (c • ·) hz

end HasVerticalPairField

end DufetelleMath.Analysis
