import Foundations.MeasureTheory.ProductL2SectionEquiv

/-! Reconstruct joint time, price, and factor fields from iterated Bochner sections. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace DufetelleMath.MeasureTheory

variable {α β κ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace κ]
  (τ : Measure α) (μ : Measure β) (γ : Measure κ) [SFinite τ] [SFinite μ] [SFinite γ]
  [SecondCountableTopology (Lp ℝ 2 γ)] [SecondCountableTopology (Lp ℝ 2 (μ.prod γ))]

local notation "H" => (Lp ℝ 2 γ : Type _)
local notation "P" => (Lp ℝ 2 (μ.prod γ) : Type _)
local notation "G" => (Lp H 2 μ : Type _)
local notation "U" => (Lp G 2 τ : Type _)
local notation "V" => (Lp P 2 τ : Type _)
local notation "J" => (Lp ℝ 2 (τ.prod (μ.prod γ)) : Type _)

/-- The joint physical field reconstructed from three square-integrable Bochner coordinates. -/
noncomputable def productL2ThreeSectionField (u : U) : J :=
  let e := productL2SectionLinearIsometryEquiv μ γ
  let r : G →L[ℝ] P := e.symm.toLinearIsometry.toContinuousLinearMap
  (productL2SectionLinearIsometryEquiv τ (μ.prod γ)).symm (r.compLpL 2 τ u)

/-- Reconstruction preserves the original three-fold square norm. -/
theorem norm_productL2ThreeSectionField (u : U) :
    ‖productL2ThreeSectionField τ μ γ u‖ = ‖u‖ := by
  let e := productL2SectionLinearIsometryEquiv μ γ
  let r : G →L[ℝ] P := e.symm.toLinearIsometry.toContinuousLinearMap
  let v : V := r.compLpL 2 τ u
  have hNorm : eLpNorm v 2 τ = eLpNorm u 2 τ := by
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable v) (Lp.aestronglyMeasurable u)
    filter_upwards [ContinuousLinearMap.coeFn_compLpL r u] with t ht
    exact (congrArg norm ht).trans (e.symm.norm_map (u t))
  calc
    _ = ‖v‖ := (productL2SectionLinearIsometryEquiv τ (μ.prod γ)).symm.norm_map v
    _ = _ := congrArg ENNReal.toReal hNorm

/-- The reconstructed joint field and the successive Bochner representatives agree in time, price, and factor. -/
theorem productL2ThreeSectionField_ae (u : U) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, (fun y => productL2ThreeSectionField τ μ γ u (t,x,y)) =ᵐ[γ]
      (fun y => u t x y) := by
  let e := productL2SectionLinearIsometryEquiv μ γ
  let r : G →L[ℝ] P := e.symm.toLinearIsometry.toContinuousLinearMap
  let v : V := r.compLpL 2 τ u
  have ht := productL2SectionLinearIsometryEquiv_symm_ae τ (μ.prod γ) v
  filter_upwards [ht,ContinuousLinearMap.coeFn_compLpL r u] with t h₁ h₂
  have hX : ∀ᵐ x ∂μ, (fun y => productL2ThreeSectionField τ μ γ u (t,x,y)) =ᵐ[γ]
      (fun y => v t (x,y)) := Measure.ae_ae_of_ae_prod h₁
  have hY := productL2SectionLinearIsometryEquiv_symm_ae μ γ (u t)
  filter_upwards [hX,hY] with x hx hy
  have he : (fun y => v t (x,y)) = (fun y => e.symm (u t) (x,y)) :=
    congrArg (fun w : P => fun y => w (x,y)) h₂
  exact hx.trans ((EventuallyEq.of_eq he).trans hy)

end DufetelleMath.MeasureTheory
