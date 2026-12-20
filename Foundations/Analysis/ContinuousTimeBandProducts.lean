import Foundations.Analysis.ContinuousBandMixedProducts
import Foundations.Analysis.BoundedBochnerTimePathCLM

/-! Multiplication preserves time-continuous square-integrable price traces. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {Band : Type*} [TopologicalSpace Band] [CompactSpace Band] [MeasurableSpace Band]
  [BorelSpace Band] {μ : Measure Band} [IsFiniteMeasure μ]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "F" => (Lp X 2 μ : Type _)

/-- A time-continuous band scalar multiplies a time-continuous
square-integrable price field with values in any real normed space. -/
noncomputable def continuousTimeBandScalarMul (b : C(Θ,C(Band,ℝ))) (u : C(Θ,F)) : C(Θ,F) :=
  ⟨fun t => continuousBandScalarMul (b t) (u t),
    ((continuousBandScalarMul (μ := μ) (X := X)).continuous.comp b.continuous).clm_apply u.continuous⟩

/-- The product controls the strong time trace norm, with the original
price-band supremum and square norms. -/
theorem norm_continuousTimeBandScalarMul_le [SecondCountableTopology Band] (b : C(Θ,C(Band,ℝ))) (u : C(Θ,F)) :
    ‖continuousTimeBandScalarMul b u‖ ≤ ‖b‖*‖u‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  have hb : 0 ≤ ‖b‖ := (norm_nonneg (b t)).trans (ContinuousMap.norm_coe_le_norm b t)
  exact (norm_continuousBandScalarMul_le (b t) (u t)).trans
    (mul_le_mul (ContinuousMap.norm_coe_le_norm b t) (ContinuousMap.norm_coe_le_norm u t) (norm_nonneg _) hb)

/-- At each time the continuous trace product represents the physical
pointwise multiplication at almost every price. -/
theorem continuousTimeBandScalarMul_apply_ae (b : C(Θ,C(Band,ℝ))) (u : C(Θ,F)) (t : Θ) :
    continuousTimeBandScalarMul b u t =ᵐ[μ] fun x => b t x • u t x :=
  continuousBandScalarMul_ae (b t) (u t)

/-- The trace product and square-integrable Bochner product give the
same field almost everywhere whenever their input representatives agree. -/
theorem ae_continuousTimeBandScalarMul_bochner (hT : 0 ≤ T) (b : C(Θ,C(Band,ℝ))) (u : C(Θ,F))
    (u₂ : Lp F 2 (volume.restrict (Ioc 0 T)))
    (hu : u₂ =ᵐ[volume.restrict (Ioc 0 T)] fun t => u (projIcc 0 T hT t)) :
    bochnerBilinearMixed (p := 2) (continuousBandScalarMul (μ := μ) (X := X))
        (boundedBochnerTimePath hT b) u₂
      =ᵐ[volume.restrict (Ioc 0 T)] fun t => continuousTimeBandScalarMul b u (projIcc 0 T hT t) := by
  let B := boundedBochnerTimePath hT b
  let P := continuousBandScalarMul (μ := μ) (X := X)
  filter_upwards [bochnerBilinearMixed_ae P B u₂,boundedBochnerTimePath_ae hT b,hu] with t hp hb hU
  change (bochnerBilinearMixed P B u₂) t = _ at hp
  rw [hp,hb,hU]
  rfl

end DufetelleMath.Analysis
