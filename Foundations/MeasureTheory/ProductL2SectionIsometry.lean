/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ProductL2Curry

/-! Linear isometry from a product L² field to its Bochner factor sections. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (γ : Measure β) [SFinite μ] [SFinite γ]
  [SecondCountableTopology (Lp ℝ 2 γ)]

local notation "H" => (Lp ℝ 2 γ : Type _)
local notation "P" => (Lp ℝ 2 (μ.prod γ) : Type _)
local notation "G" => (Lp H 2 μ : Type _)

noncomputable local instance : MeasurableSpace H := borel H
noncomputable local instance : BorelSpace H := ⟨rfl⟩

omit [MeasurableSpace α] [SFinite γ] [SecondCountableTopology (Lp ℝ 2 γ)] in
private theorem productL2Section_eq_of_sectionAE (f g : α × β → ℝ) (x : α)
    (h : (fun y => f (x,y)) =ᵐ[γ] fun y => g (x,y)) :
    productL2Section γ f x = productL2Section γ g x := by
  by_cases hf : MemLp (fun y => f (x,y)) 2 γ
  · have hg := hf.ae_eq h
    unfold productL2Section
    rw [dite_eq_left hf,dite_eq_left hg]
    exact MemLp.toLp_congr hf hg h
  · have hg : ¬ MemLp (fun y => g (x,y)) 2 γ := fun hg => hf (hg.ae_eq h.symm)
    unfold productL2Section
    rw [dite_eq_right hf,dite_eq_right hg]

private noncomputable def productL2MeasurableRepresentative (f : P) : α × β → ℝ :=
  (Lp.aestronglyMeasurable f).mk f

omit [SFinite μ] [SFinite γ] [SecondCountableTopology (Lp ℝ 2 γ)] in
private theorem productL2MeasurableRepresentative_measurable (f : P) :
    Measurable (productL2MeasurableRepresentative μ γ f) :=
  (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable

omit [SFinite μ] [SFinite γ] [SecondCountableTopology (Lp ℝ 2 γ)] in
private theorem productL2MeasurableRepresentative_ae (f : P) :
    f =ᵐ[μ.prod γ] productL2MeasurableRepresentative μ γ f :=
  (Lp.aestronglyMeasurable f).ae_eq_mk

omit [SFinite μ] [SFinite γ] [SecondCountableTopology (Lp ℝ 2 γ)] in
private theorem memLp_productL2MeasurableRepresentative (f : P) :
    MemLp (productL2MeasurableRepresentative μ γ f) 2 (μ.prod γ) :=
  (Lp.memLp f).ae_eq (productL2MeasurableRepresentative_ae μ γ f)

private noncomputable def sectionsValue (f : P) : G :=
  (memLp_productL2Section μ γ _ (productL2MeasurableRepresentative_measurable μ γ f)
    (memLp_productL2MeasurableRepresentative μ γ f)).toLp _

private theorem sectionsValue_ae (f : P) : sectionsValue μ γ f =ᵐ[μ] productL2Section γ f := by
  let r := productL2MeasurableRepresentative μ γ f
  have h := (memLp_productL2Section μ γ r (productL2MeasurableRepresentative_measurable μ γ f)
    (memLp_productL2MeasurableRepresentative μ γ f)).coeFn_toLp
  have he : ∀ᵐ x ∂μ, (fun y => f (x,y)) =ᵐ[γ] fun y => r (x,y) :=
    Measure.ae_ae_of_ae_prod (productL2MeasurableRepresentative_ae μ γ f)
  exact h.trans (he.mono fun x hx => productL2Section_eq_of_sectionAE γ r f x (EventuallyEq.symm hx))

omit [SecondCountableTopology (Lp ℝ 2 γ)] in
private theorem ae_productField_memLp_section (f : P) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x,y)) 2 γ := by
  let r := productL2MeasurableRepresentative μ γ f
  have hr := productL2MeasurableRepresentative_measurable μ γ f
  have hi := (memLp_productL2MeasurableRepresentative μ γ f).integrable_sq
  filter_upwards [hi.prod_right_ae,Measure.ae_ae_of_ae_prod (productL2MeasurableRepresentative_ae μ γ f)] with x hx he
  have hm : Measurable (fun y => r (x,y)) := hr.comp measurable_prodMk_left
  have hp : MemLp (fun y => r (x,y)) 2 γ := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hx
  have he' : (fun y => f (x,y)) =ᵐ[γ] fun y => r (x,y) := he
  exact hp.ae_eq (EventuallyEq.symm he')

/-- The factor-section map preserves the original product-space `L²`
norm and is linear on the actual equivalence classes. -/
noncomputable def productL2SectionLinearIsometry : P →ₗᵢ[ℝ] G where
  toFun := sectionsValue μ γ
  map_add' f g := by
    apply Lp.ext
    filter_upwards [sectionsValue_ae μ γ (f+g),sectionsValue_ae μ γ f,sectionsValue_ae μ γ g,
      ae_productField_memLp_section μ γ f,ae_productField_memLp_section μ γ g,
      Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g),Lp.coeFn_add (sectionsValue μ γ f) (sectionsValue μ γ g)] with x hfg hF hG hf hg ha hs
    rw [hfg,hs,Pi.add_apply,hF,hG]
    have he : productL2Section γ (f+g : P) x = productL2Section γ (fun z => f z+g z) x :=
      productL2Section_eq_of_sectionAE γ _ _ x ha
    rw [he]
    unfold productL2Section
    rw [dite_eq_left hf,dite_eq_left hg,dite_eq_left (show MemLp (fun y => f (x,y)+g (x,y)) 2 γ from hf.add hg)]
    exact MemLp.toLp_add hf hg
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [sectionsValue_ae μ γ (c • f),sectionsValue_ae μ γ f,ae_productField_memLp_section μ γ f,
      Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c f),Lp.coeFn_smul c (sectionsValue μ γ f)] with x hcf hF hf hc hs
    change sectionsValue μ γ (c • f) x = (c • sectionsValue μ γ f) x
    rw [hcf,hs,Pi.smul_apply,hF]
    have he : productL2Section γ (c • f : P) x = productL2Section γ (fun z => c • f z) x :=
      productL2Section_eq_of_sectionAE γ _ _ x hc
    rw [he]
    unfold productL2Section
    rw [dite_eq_left hf,dite_eq_left (show MemLp (fun y => c • f (x,y)) 2 γ from hf.const_smul c)]
    exact MemLp.toLp_const_smul c hf
  norm_map' f := by
    let r := productL2MeasurableRepresentative μ γ f
    let hr := memLp_productL2MeasurableRepresentative μ γ f
    have he : hr.toLp r = f := by apply Lp.ext; exact hr.coeFn_toLp.trans (productL2MeasurableRepresentative_ae μ γ f).symm
    exact (norm_productL2Section_toLp_eq μ γ r (productL2MeasurableRepresentative_measurable μ γ f) hr).trans (congrArg norm he)

/-- The linear isometry has the original `L²` factor section almost everywhere. -/
theorem productL2SectionLinearIsometry_ae (f : P) :
    productL2SectionLinearIsometry μ γ f =ᵐ[μ] productL2Section γ f := sectionsValue_ae μ γ f

/-- The iterated representatives recover the original product field almost everywhere
in price and then in factor. -/
theorem productL2SectionLinearIsometry_apply_ae (f : P) :
    ∀ᵐ x ∂μ, (fun y => productL2SectionLinearIsometry μ γ f x y) =ᵐ[γ] fun y => f (x,y) := by
  filter_upwards [productL2SectionLinearIsometry_ae μ γ f,ae_productField_memLp_section μ γ f]
    with x hSection hf
  have h : productL2Section γ f x = hf.toLp (fun y => f (x,y)) := by
    unfold productL2Section
    exact dite_eq_left hf
  rw [hSection,h]
  exact hf.coeFn_toLp

end DufetelleMath.MeasureTheory
