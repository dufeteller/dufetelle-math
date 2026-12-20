import Foundations.Analysis.ProductL2SectionBandMultiplier
import Foundations.Analysis.ContinuousTimeBandProducts
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Multiplication and sectioning of actual time-continuous product-space pivots. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

open DufetelleMath.MeasureTheory

variable {Band Factor : Type*} [TopologicalSpace Band] [CompactSpace Band] [MeasurableSpace Band]
  [BorelSpace Band] [SecondCountableTopology Band] [MeasurableSpace Factor]
  (μ : Measure Band) (γ : Measure Factor) [IsFiniteMeasure μ] [SFinite γ]
  [SecondCountableTopology (Lp ℝ 2 γ)]

local notation "P" => (Lp ℝ 2 (μ.prod γ) : Type _)
local notation "S" => productL2SectionLinearIsometry μ γ

/-- The product-space price multiplier is bounded bilinear. -/
noncomputable def productBandScalarMulCLM : C(Band,ℝ) →L[ℝ] P →L[ℝ] P := by
  let M := productBandScalarMul μ γ
  let L : C(Band,ℝ) →ₗ[ℝ] P →ₗ[ℝ] P := LinearMap.mk₂ ℝ M
    (fun b c u => by
      apply (S).injective
      simp only [M,productL2Section_productBandScalarMul,map_add,add_apply])
    (fun q b u => by
      apply (S).injective
      simp only [M,productL2Section_productBandScalarMul,map_smul,smul_apply])
    (fun b u v => by
      apply (S).injective
      simp only [M,productL2Section_productBandScalarMul,map_add])
    (fun q b u => by
      apply (S).injective
      simp only [M,productL2Section_productBandScalarMul,map_smul])
  exact L.mkContinuous₂ 1 (fun b u => by
    change ‖M b u‖ ≤ 1*‖b‖*‖u‖
    simpa only [one_mul] using norm_productBandScalarMul_le μ γ b u)

/-- A continuous coefficient path acts on the strong joint time trace. -/
noncomputable def continuousTimeProductBandScalarMul {T : ℝ}
    (b : C(Icc (0 : ℝ) T,C(Band,ℝ))) (u : C(Icc (0 : ℝ) T,P)) : C(Icc (0 : ℝ) T,P) :=
  ⟨fun t => productBandScalarMulCLM μ γ (b t) (u t),
    ((productBandScalarMulCLM μ γ).continuous.comp b.continuous).clm_apply u.continuous⟩

/-- The strong time trace budget is independent of the duration and factor measure. -/
theorem norm_continuousTimeProductBandScalarMul_le {T : ℝ}
    (b : C(Icc (0 : ℝ) T,C(Band,ℝ))) (u : C(Icc (0 : ℝ) T,P)) :
    ‖continuousTimeProductBandScalarMul μ γ b u‖ ≤ ‖b‖*‖u‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  have hb : 0 ≤ ‖b‖ := (norm_nonneg (b t)).trans (ContinuousMap.norm_coe_le_norm b t)
  exact (norm_productBandScalarMul_le μ γ (b t) (u t)).trans
    (mul_le_mul (ContinuousMap.norm_coe_le_norm b t) (ContinuousMap.norm_coe_le_norm u t)
      (norm_nonneg _) hb)

/-- The actual trace product agrees at every time with the factor-valued band product. -/
theorem productL2Section_continuousTimeProductBandScalarMul {T : ℝ}
    (b : C(Icc (0 : ℝ) T,C(Band,ℝ))) (u : C(Icc (0 : ℝ) T,P)) (t : Icc (0 : ℝ) T) :
    S (continuousTimeProductBandScalarMul μ γ b u t) = continuousBandScalarMul (b t) (S (u t)) :=
  productL2Section_productBandScalarMul μ γ (b t) (u t)

/-- The joint Bochner state product and the strong trace product coincide whenever
state and trace represent the same original field. -/
theorem ae_continuousTimeProductBandScalarMul_bochner {T : ℝ} (hT : 0 ≤ T)
    (b : C(Icc (0 : ℝ) T,C(Band,ℝ))) (u : C(Icc (0 : ℝ) T,P))
    (v : Lp P 2 (volume.restrict (Ioc 0 T)))
    (hv : v =ᵐ[volume.restrict (Ioc 0 T)] fun t => u (projIcc 0 T hT t)) :
    bochnerBilinearMixed (productBandScalarMulCLM μ γ) (boundedBochnerTimePath hT b) v
      =ᵐ[volume.restrict (Ioc 0 T)] fun t => continuousTimeProductBandScalarMul μ γ b u (projIcc 0 T hT t) := by
  let M := productBandScalarMulCLM μ γ
  let B := boundedBochnerTimePath hT b
  filter_upwards [bochnerBilinearMixed_ae M B v,boundedBochnerTimePath_ae hT b,hv] with t hp hb hU
  change (bochnerBilinearMixed M B v) t = _ at hp
  rw [hp,hb,hU]
  rfl

end DufetelleMath.Analysis
