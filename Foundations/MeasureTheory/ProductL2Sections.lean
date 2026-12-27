/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ProductL2Mean
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Bases

/-! Measurable square-integrable factor sections of a square-integrable product field. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace DufetelleMath.MeasureTheory

private theorem measurable_of_dist_to_const {α E : Type*} [MeasurableSpace α] [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {f : α → E}
    (hf : ∀ g : E, Measurable (fun x => dist (f x) g)) : Measurable f := by
  classical
  apply measurable_of_isOpen
  intro U hU
  choose r hr hB using Metric.isOpen_iff.mp hU
  let B (z : E) := if hz : z ∈ U then Metric.ball z (r z hz) else ∅
  have hN (z : E) (hz : z ∈ U) : B z ∈ 𝓝[U] z := by
    rw [show B z = Metric.ball z (r z hz) from dite_eq_left hz]
    exact mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (hr z hz))
  obtain ⟨s,hs,hsC,hsU⟩ := countable_cover_nhdsWithin hN
  have he : U = ⋃ z ∈ s, B z := le_antisymm hsU (iUnion₂_subset fun z hz => by
    rw [show B z = Metric.ball z (r z (hs hz)) from dite_eq_left (hs hz)]
    exact hB z (hs hz))
  rw [he,preimage_iUnion₂]
  apply MeasurableSet.biUnion hsC
  intro z hz
  rw [show B z = Metric.ball z (r z (hs hz)) from dite_eq_left (hs hz)]
  exact measurableSet_lt (hf z) measurable_const

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (γ : Measure β) [SFinite μ] [SFinite γ]
  [SecondCountableTopology (Lp ℝ 2 γ)]

local notation "H" => (Lp ℝ 2 γ : Type _)

noncomputable local instance : MeasurableSpace H := borel H
noncomputable local instance : BorelSpace H := ⟨rfl⟩

/-- The factor section of a measurable product field is represented in
`L²` whenever the section is square-integrable, and is zero otherwise. -/
noncomputable def productL2Section (f : α × β → ℝ) (x : α) : H := by
  classical
  exact if h : MemLp (fun y => f (x,y)) 2 γ then h.toLp _ else 0

omit [MeasurableSpace α] [SFinite γ] [SecondCountableTopology (Lp ℝ 2 γ)] in
private theorem productL2Section_good_eq (f : α × β → ℝ) (x : α)
    (h : MemLp (fun y => f (x,y)) 2 γ) : productL2Section γ f x = h.toLp _ := by
  unfold productL2Section
  exact dite_eq_left h

omit [SFinite γ] [SecondCountableTopology (Lp ℝ 2 γ)] in
private theorem integral_sq_eq_norm_productL2Section (u : H) : (∫ y, (u y)^2 ∂γ) = ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp [pow_two])

/-- A measurable product field has measurable square-integrable factor
sections in its separable factor pivot. -/
theorem measurable_productL2Section (f : α × β → ℝ) (hf : Measurable f) :
    Measurable (productL2Section γ f) := by
  classical
  let a (x : α) := ∫⁻ y, ENNReal.ofReal ((f (x,y))^2) ∂γ
  have ha : Measurable a := (show Measurable (fun z : α × β => ENNReal.ofReal ((f z)^2)) from
    (hf.pow_const 2).ennreal_ofReal).lintegral_prod_right'
  have hgood (x : α) : MemLp (fun y => f (x,y)) 2 γ ↔ a x < ⊤ := by
    have hfx : Measurable (fun y => f (x,y)) := hf.comp measurable_prodMk_left
    rw [memLp_two_iff_integrable_sq hfx.aestronglyMeasurable]
    constructor
    · intro h
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mp h.2
    · intro h
      exact ⟨(hfx.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr h⟩
  apply measurable_of_dist_to_const
  intro g
  let g₀ := (Lp.aestronglyMeasurable g).mk g
  have hmg : Measurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have hrep : g =ᵐ[γ] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  let b (x : α) := Real.sqrt (∫ y, (f (x,y)-g₀ y)^2 ∂γ)
  have hmb : Measurable b := Real.continuous_sqrt.measurable.comp
    ((hf.sub (hmg.comp measurable_snd)).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hb (x : α) (h : a x < ⊤) : dist (productL2Section γ f x) g = b x := by
    let F := productL2Section γ f x
    have hx : MemLp (fun y => f (x,y)) 2 γ := (hgood x).mpr h
    have hF : F =ᵐ[γ] fun y => f (x,y) := by
      change productL2Section γ f x =ᵐ[γ] _
      rw [productL2Section_good_eq γ f x hx]
      exact hx.coeFn_toLp
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (F-g)),← integral_sq_eq_norm_productL2Section γ (F-g)]
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards [hF,hrep,Lp.coeFn_sub F g] with y h₀ h₁ h₂
    rw [h₂,Pi.sub_apply,h₀,h₁]
  have hEq : (fun x => dist (productL2Section γ f x) g) = Set.piecewise {x | a x < ⊤} b (fun _ => ‖g‖) := by
    funext x
    by_cases h : a x < ⊤
    · exact (hb x h).trans (Set.piecewise_eq_of_mem {y : α | a y < ⊤} b (fun _ => ‖g‖) h).symm
    · have hLp : ¬ MemLp (fun y => f (x,y)) 2 γ := fun hx => h ((hgood x).mp hx)
      rw [productL2Section,dite_eq_right hLp,dist_zero_left]
      exact (Set.piecewise_eq_of_notMem {y : α | a y < ⊤} b (fun _ => ‖g‖) h).symm
  rw [hEq]
  exact hmb.piecewise (measurableSet_lt ha measurable_const) measurable_const

end DufetelleMath.MeasureTheory
