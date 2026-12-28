/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ProductL2SectionIsometry
import Foundations.MeasureTheory.ProductL2Mean
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Reconstruct square-integrable joint fields from their Bochner sections. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (γ : Measure β) [SFinite μ] [SFinite γ]
  [SecondCountableTopology (Lp ℝ 2 γ)]

local notation "H" => (Lp ℝ 2 γ : Type _)
local notation "P" => (Lp ℝ 2 (μ.prod γ) : Type _)
local notation "G" => (Lp H 2 μ : Type _)
local notation "L" => productL2SectionLinearIsometry μ γ

private theorem indicatorConstLp_mem_productL2Section_range {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : H) :
    indicatorConstLp 2 hs hμs c ∈ range L := by
  let e : Lp ℝ 2 μ := indicatorConstLp 2 hs hμs 1
  let f : P := productL2TensorRight μ (Lp.memLp c) e
  refine ⟨f, Lp.ext ?_⟩
  have he : e =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have hg : indicatorConstLp 2 hs hμs c =ᵐ[μ] s.indicator (fun _ => c) := indicatorConstLp_coeFn
  have hf : ∀ᵐ t ∂μ, (fun x => f (t,x)) =ᵐ[γ] (fun x => e t*c x) :=
    Measure.ae_ae_of_ae_prod (productL2TensorRight_ae μ (Lp.memLp c) e)
  filter_upwards [productL2SectionLinearIsometry_apply_ae μ γ f,hf,he,hg] with t ht ht' he' hg'
  apply Lp.ext
  have h : (fun x => L f t x) =ᵐ[γ] fun x => e t*c x := ht.trans ht'
  filter_upwards [h,Lp.coeFn_zero (E := ℝ) (p := 2) (μ := γ)] with x hx hx₀
  by_cases hm : t ∈ s
  · have he₁ : e t = 1 := he'.trans (indicator_of_mem hm _)
    have hg₁ : indicatorConstLp 2 hs hμs c t = c := hg'.trans (indicator_of_mem hm _)
    exact hx.trans (by rw [he₁,one_mul,hg₁])
  · have he₀ : e t = 0 := he'.trans (indicator_of_notMem hm _)
    have hg₀ : indicatorConstLp 2 hs hμs c t = 0 := hg'.trans (indicator_of_notMem hm _)
    exact hx.trans (by rw [he₀,zero_mul,hg₀,hx₀,Pi.zero_apply])

/-- Every square-time Bochner family of square-integrable factor sections is a joint square-integrable field. -/
theorem productL2SectionLinearIsometry_surjective : Function.Surjective L := by
  intro g
  let K : P →ₗᵢ[ℝ] G := L
  have hClosed : IsClosed (range K) := K.isometry.isClosedEmbedding.isClosed_range
  refine Lp.induction (E := H) (μ := μ) (p := 2) (by norm_num) (fun u : G => u ∈ range K)
    ?_ ?_ hClosed g
  · intro c s hs hμs
    simpa only [Lp.simpleFunc.coe_indicatorConst] using
      indicatorConstLp_mem_productL2Section_range μ γ hs hμs.ne c
  · intro f g hf hg _ hF hG
    obtain ⟨u,hu⟩ := hF
    obtain ⟨v,hv⟩ := hG
    exact ⟨u+v,(K.map_add u v).trans (congrArg₂ (· + ·) hu hv)⟩

/-- Fubini's isometry between joint and iterated scalar square-integrable fields. -/
noncomputable def productL2SectionLinearIsometryEquiv : P ≃ₗᵢ[ℝ] G :=
  LinearIsometryEquiv.ofSurjective L (productL2SectionLinearIsometry_surjective μ γ)

/-- The inverse reconstructs the original factor sections almost everywhere. -/
theorem productL2SectionLinearIsometryEquiv_symm_ae (g : G) :
    ∀ᵐ t ∂μ, (fun x => (productL2SectionLinearIsometryEquiv μ γ).symm g (t,x)) =ᵐ[γ]
      (fun x => g t x) := by
  let e := productL2SectionLinearIsometryEquiv μ γ
  have h : L (e.symm g) = g := e.apply_symm_apply g
  exact (productL2SectionLinearIsometry_apply_ae μ γ (e.symm g)).mono fun t ht => by
    have he : L (e.symm g) t = g t := congrArg (fun w : G => w t) h
    exact ht.symm.trans (EventuallyEq.of_eq (congrArg (fun w : H => (w : β → ℝ)) he))

end DufetelleMath.MeasureTheory
