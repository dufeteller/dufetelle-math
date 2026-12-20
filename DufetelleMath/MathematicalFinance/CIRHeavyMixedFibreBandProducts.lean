import DufetelleMath.MathematicalFinance.CIRSquareRootFibrePriceBand
import Foundations.Analysis.ContinuousBandMixedProducts
import Foundations.Analysis.BoundedBochnerTimePathCLM

/-! Complementary scalar and factor-valued norms in the top price-order CIR products. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance mixedBandGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance mixedBandGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μe" => cirEnergyMeasure ν rate j true
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "I" => Icc j (j+1)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (1+y))
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "H₀" => (Lp ℝ 2 ((gammaMeasure ν rate).withDensity (fun _ => ENNReal.ofReal (1 : ℝ))) : Type)

/-- The highest heavy scalar derivative pairs with the square-time, continuous-in-price fibre of a heavy energy state. -/
theorem norm_cirHeavyMixedSquareRootFibreBandProduct {μ : Measure I} [IsFiniteMeasure μ]
    (P : V →L[ℝ] C(I,H)) {K : ℝ} (hP : ‖P‖ ≤ K)
    (b : Lp (Lp ℝ 2 μ) ⊤ τ) (u : Lp V 2 τ) :
    ‖bochnerBilinearMixed (continuousBandVectorMul (μ := μ) (X := H)).flip b (P.compLpL 2 τ u)‖ ≤
      ‖b‖*(K*‖u‖) := by
  have hLift : ‖P.compLpL 2 τ‖ ≤ K := (ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := τ) P).trans hP
  exact (norm_mixedContinuousBandVectorMul_flip_le b (P.compLpL 2 τ u)).trans
    (mul_le_mul_of_nonneg_left ((P.compLpL 2 τ).le_of_opNorm_le hLift u) (norm_nonneg b))

/-- The highest light scalar derivative pairs against the continuous time and price band of the heavy state. -/
theorem norm_cirLightMixedSquareRootFibreBandProduct {μ : Measure I} [IsFiniteMeasure μ]
    (hT : 0 ≤ T) (r : C(Θ,C(I,H₀))) {K : ℝ} (hrB : ‖r‖ ≤ K) (b : Lp (Lp ℝ 2 μ) 2 τ) :
    ‖bochnerBilinearMixed (continuousBandVectorMul (μ := μ) (X := H₀)) (boundedBochnerTimePath hT r) b‖ ≤ K*‖b‖ :=
  (norm_mixedContinuousBandVectorMul_le (boundedBochnerTimePath hT r) b).trans
    (mul_le_mul_of_nonneg_right ((norm_boundedBochnerTimePath_le hT r).trans hrB) (norm_nonneg b))

end DufetelleMath.MathematicalFinance
