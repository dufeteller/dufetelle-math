import DufetelleMath.MathematicalFinance.PeriodicPhysicalNonlinearSource

/-! Real analyticity of the nonlinear source on the physical-data radius. -/

open MeasureTheory Set
open scoped ENNReal Ring

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private abbrev Z := PeriodicSobolevTimeAlgebra hT s
private noncomputable abbrev Y (T : ℝ) (s : ℕ) :=
  Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The factorized source is real analytic in any analytic family of
inputs whose four relative perturbations lie in the open unit ball. -/
theorem analyticAt_periodicNormalizedNonlinearSource {e : E}
    (p ρ η b : E → Z (hT := hT) (s := s)) (c sqrtc : Z (hT := hT) (s := s))
    (x : E → Fin 4 → Z (hT := hT) (s := s))
    (hp : AnalyticAt ℝ p e) (hρ : AnalyticAt ℝ ρ e) (hη : AnalyticAt ℝ η e) (hb : AnalyticAt ℝ b e)
    (hx : ∀ i, AnalyticAt ℝ (fun z => x z i) e)
    (hu : ∀ i, ‖x e i‖ < 1) :
    AnalyticAt ℝ (fun z => periodicNormalizedNonlinearSource (p z) (ρ z) (η z) (b z) c sqrtc (x z)) e :=
  BanachLSV.analyticAt_normalizedNonlinearSource (periodicTimeAlgebraSourceOperator (hT := hT) (s := s)) _ _ _ _ c sqrtc x
    hp hρ hη hb hx hu

/-- The physical-data source on the increments of density, local variance,
factor variance, correlation, factor volatility and drift, in that order. -/
noncomputable def periodicPhysicalNonlinearSourceOnIncrements
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s)) (d : Fin 6 → Z (hT := hT) (s := s)) : Y T s :=
  periodicPhysicalNonlinearSource a v p ρ η b sqrtc (d 1) (d 2) (d 0) (d 3) (d 4) (d 5)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The physical-data source is real analytic throughout the increment
ball under the finite-radius inequalities of Section 5. -/
theorem analyticOnNhd_periodicPhysicalNonlinearSourceOnIncrements
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s))
    {R : ℝ} (hR : R ≤ 1)
    (hra : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hrv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hrq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2) :
    AnalyticOnNhd ℝ (periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc)
      (Metric.ball 0 R) :=
  (BanachLSV.analyticOnNhd_and_norm_sourceOnIncrements
    (periodicTimeAlgebraFibreProjection (hT := hT) (s := s)) (norm_periodicTimeAlgebraFibreProjection_le (hT := hT) (s := s))
    (periodicTimeAlgebraSourceOperator (hT := hT) (s := s)) (norm_periodicTimeAlgebraSourceOperator_le (hT := hT) (s := s))
    p v ρ η b (periodicPhysicalPriceCoefficient a v p) sqrtc a⁻¹ʳ v⁻¹ʳ
    (periodicPriceFibreAverage p)⁻¹ʳ (periodicPriceFibreAverage (v*p))⁻¹ʳ hR hra hrv hrq hrA).1

end DufetelleMath.MathematicalFinance
