/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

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

set_option maxHeartbeats 1500000 in
/-- The four relative increments satisfy the half-ball conditions for some
positive radius below any prescribed positive cap. -/
theorem exists_periodicPhysicalSourceRadius
    (a v p : Z (hT := hT) (s := s)) {cap : ℝ} (hcap : 0 < cap) :
    ∃ R : ℝ, 0 < R ∧ R ≤ cap ∧ R ≤ 1 ∧ R * ‖a⁻¹ʳ‖ ≤ 1/2 ∧ R * ‖v⁻¹ʳ‖ ≤ 1/2 ∧
      R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2 ∧
      R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2 := by
  let A := ‖a⁻¹ʳ‖
  let V := ‖v⁻¹ʳ‖
  let Q := ‖(periodicPriceFibreAverage p)⁻¹ʳ‖
  let M := (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖
  have hA : 0 ≤ A := norm_nonneg _
  have hV : 0 ≤ V := norm_nonneg _
  have hQ : 0 ≤ Q := norm_nonneg _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let C := 1 + A + V + Q + M
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  let R₀ := (2*C)⁻¹
  let R := min R₀ cap
  have hR₀ : 0 < R₀ := inv_pos.mpr (by linarith)
  have hR₁ : R₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have half {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ C) : R * x ≤ 1/2 := by
    have hb : R₀ * x ≤ 1/2 := by
      have hc : 0 < 2*C := by linarith
      change (2*C)⁻¹*x ≤ 1/2
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ hc).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right (min_le_left R₀ cap) hx₀).trans hb
  have ha := half hA (by dsimp only [C]; linarith)
  have hv := half hV (by dsimp only [C]; linarith)
  have hq := half hQ (by dsimp only [C]; linarith)
  have h := half hM (by dsimp only [C]; linarith)
  refine ⟨R, lt_min hR₀ hcap, min_le_right _ _, (min_le_left _ _).trans hR₁, ha, hv, hq, ?_⟩
  rw [mul_assoc]
  exact h

set_option maxHeartbeats 1500000 in
/-- At the origin a positive admissible radius exists for any reference
fields in the time algebra. -/
theorem analyticAt_periodicPhysicalNonlinearSourceOnIncrements_zero
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s)) :
    AnalyticAt ℝ (periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc) 0 := by
  obtain ⟨R,hR,_,hR₁,ha,hv,hq,hA⟩ := exists_periodicPhysicalSourceRadius a v p zero_lt_one
  let _ : CompleteSpace (periodicSobolevHn 1 1 s) := completeSpace_periodicSobolevHn 1 1 s
  exact analyticOnNhd_periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc hR₁ ha hv hq hA 0
    (Metric.mem_ball_self hR)

set_option maxHeartbeats 1500000 in
/-- The state slice of the physical source, with all data fixed, is
analytic at zero in the periodic algebra. -/
theorem analyticAt_periodicPhysicalNonlinearSource_state_zero
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s)) :
    AnalyticAt ℝ (fun z => periodicPhysicalNonlinearSource a v p ρ η b sqrtc 0 0 z 0 0 0) 0 := by
  let E := Z (hT := hT) (s := s)
  let J : E →L[ℝ] (Fin 6 → E) := ContinuousLinearMap.pi
    (fun i => if i = 0 then ContinuousLinearMap.id ℝ E else 0)
  let F := periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc
  have hF : AnalyticAt ℝ F (J 0) := by
    rw [map_zero]
    exact analyticAt_periodicPhysicalNonlinearSourceOnIncrements_zero a v p ρ η b sqrtc
  have he : F ∘ J = (fun z => periodicPhysicalNonlinearSource a v p ρ η b sqrtc 0 0 z 0 0 0) := by
    funext z
    have hj₀ : J z 0 = z := rfl
    have hj₁ : J z 1 = 0 := rfl
    have hj₂ : J z 2 = 0 := rfl
    have hj₃ : J z 3 = 0 := rfl
    have hj₄ : J z 4 = 0 := rfl
    have hj₅ : J z 5 = 0 := rfl
    change periodicPhysicalNonlinearSource a v p ρ η b sqrtc (J z 1) (J z 2) (J z 0) (J z 3) (J z 4) (J z 5) = _
    rw [hj₀, hj₁, hj₂, hj₃, hj₄, hj₅]
  exact he ▸ hF.comp (J.analyticAt 0)

end DufetelleMath.MathematicalFinance
