/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ProductL2Sections

/-! Isometric factor section observation for square-integrable product fields. -/

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (γ : Measure β) [SFinite μ] [SFinite γ]
  [SecondCountableTopology (Lp ℝ 2 γ)]

local notation "H" => (Lp ℝ 2 γ : Type _)

noncomputable local instance : MeasurableSpace H := borel H
noncomputable local instance : BorelSpace H := ⟨rfl⟩

private theorem integral_normsq_lp_two {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {m : Measure Ω} (f : Lp X 2 m) :
    (∫ x, ‖f x‖^2 ∂m) = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ => (real_inner_self_eq_norm_sq _).symm)

omit [SecondCountableTopology (Lp ℝ 2 γ)] in
/-- The factor pivot norm squared is the corresponding sectional square
integral, almost everywhere in the price variable. -/
theorem productL2Section_norm_sq_ae (f : α × β → ℝ) (hf : Measurable f) (hLp : MemLp f 2 (μ.prod γ)) :
    (fun x => ‖productL2Section γ f x‖^2) =ᵐ[μ] fun x => ∫ y, (f (x,y))^2 ∂γ := by
  have hI : Integrable (fun z => (f z)^2) (μ.prod γ) := hLp.integrable_sq
  filter_upwards [hI.prod_right_ae] with x hx
  have hMeas : Measurable (fun y => f (x,y)) := hf.comp measurable_prodMk_left
  have hxLp : MemLp (fun y => f (x,y)) 2 γ := (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr hx
  have hxP : productL2Section γ f x = hxLp.toLp (fun y => f (x,y)) := by
    unfold productL2Section
    exact dite_eq_left hxLp
  have he : productL2Section γ f x =ᵐ[γ] fun y => f (x,y) := by rw [hxP]; exact hxLp.coeFn_toLp
  calc
    _ = ∫ y, ‖productL2Section γ f x y‖^2 ∂γ := (integral_normsq_lp_two _).symm
    _ = _ := integral_congr_ae (he.mono fun y hy => by
      change ‖productL2Section γ f x y‖^2 = (f (x,y))^2
      change productL2Section γ f x y = f (x,y) at hy
      rw [hy,Real.norm_eq_abs,sq_abs])

/-- The factor sections of a square-integrable measurable product field
are square-integrable in price as a Bochner field valued in the factor pivot. -/
theorem memLp_productL2Section (f : α × β → ℝ) (hf : Measurable f) (hLp : MemLp f 2 (μ.prod γ)) :
    MemLp (productL2Section γ f) 2 μ := by
  have hMeas := (measurable_productL2Section γ f hf).aestronglyMeasurable (μ := μ)
  have he := productL2Section_norm_sq_ae μ γ f hf hLp
  have hI : Integrable (fun z => (f z)^2) (μ.prod γ) := hLp.integrable_sq
  have hNorm : Integrable (fun x => ‖productL2Section γ f x‖^2) μ := hI.integral_prod_left.congr he.symm
  exact (memLp_norm_iff hMeas).mp ((memLp_two_iff_integrable_sq hMeas.norm).mpr hNorm)

/-- The Bochner factor section norm is exactly the original product-space
square norm. -/
theorem norm_productL2Section_toLp_eq (f : α × β → ℝ) (hf : Measurable f) (hLp : MemLp f 2 (μ.prod γ)) :
    ‖(memLp_productL2Section μ γ f hf hLp).toLp (productL2Section γ f)‖ = ‖hLp.toLp f‖ := by
  let w := (memLp_productL2Section μ γ f hf hLp).toLp (productL2Section γ f)
  let q := hLp.toLp f
  suffices hs : ‖w‖^2 = ‖q‖^2 from (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  have hI : Integrable (fun z => (f z)^2) (μ.prod γ) := hLp.integrable_sq
  have hw : w =ᵐ[μ] productL2Section γ f := (memLp_productL2Section μ γ f hf hLp).coeFn_toLp
  have hq : q =ᵐ[μ.prod γ] f := hLp.coeFn_toLp
  have he := productL2Section_norm_sq_ae μ γ f hf hLp
  have hw' : (fun x => ‖w x‖^2) =ᵐ[μ] fun x => ‖productL2Section γ f x‖^2 :=
    hw.mono fun _ hx => congrArg (fun z : H => ‖z‖^2) hx
  calc
    ‖w‖^2 = ∫ x, ‖w x‖^2 ∂μ := (integral_normsq_lp_two w).symm
    _ = ∫ x, ∫ y, (f (x,y))^2 ∂γ ∂μ := integral_congr_ae (hw'.trans he)
    _ = ∫ z, (f z)^2 ∂μ.prod γ := (integral_prod (fun z => (f z)^2) hI).symm
    _ = ∫ z, ‖q z‖^2 ∂μ.prod γ := integral_congr_ae (hq.mono fun z hz => by
      change (f z)^2 = ‖q z‖^2
      rw [hz,Real.norm_eq_abs,sq_abs])
    _ = ‖q‖^2 := integral_normsq_lp_two q

end DufetelleMath.MeasureTheory
