import DufetelleMath.MathematicalFinance.PeriodicConformingSpaceTime

/-! Graph error of a conforming minimizer certified in the Hilbert source norm. -/

open MeasureTheory Set LSV

namespace DufetelleMath.Analysis

variable {X Y U : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A minimizer relative to the source chart inherits the residual
certificate and the same best-candidate graph bound. -/
theorem norm_inverse_sub_le_of_chart_minimum
    (L : X →L[ℝ] Y) (hL : L.IsInvertible) {B : ℝ} (hB : ‖L.inverse‖ ≤ B)
    (e : Y ≃L[ℝ] U) (he : ‖e.symm.toContinuousLinearMap‖ ≤ 1)
    (f : Y) (w v : X) (hm : ‖e (L w-f)‖ ≤ ‖e (L v-f)‖) :
    ‖L.inverse f - w‖ ≤ B * ‖e.toContinuousLinearMap.comp L‖ * ‖L.inverse f - v‖ := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans hB
  have hE (a : Y) : ‖a‖ ≤ ‖e a‖ := by
    have h := e.symm.toContinuousLinearMap.le_of_opNorm_le he (e a)
    change ‖e.symm (e a)‖ ≤ 1 * ‖e a‖ at h
    rwa [e.symm_apply_apply,one_mul] at h
  have hA : ‖e (L v-f)‖ ≤ ‖e.toContinuousLinearMap.comp L‖ * ‖L.inverse f-v‖ := by
    have eq : f-L v = L (L.inverse f-v) := by rw [map_sub,hL.self_apply_inverse]
    rw [show L v-f = -(f-L v) by abel, map_neg, norm_neg, eq]
    exact (e.toContinuousLinearMap.comp L).le_opNorm _
  exact (norm_inverse_sub_le_residual L hL hB f w).trans
    (by rw [norm_sub_rev f (L w), mul_assoc]
        exact mul_le_mul_of_nonneg_left (((hE (L w-f)).trans hm).trans hA) hB₀)

end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev μ (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
private abbrev X (T : ℝ) (s : ℕ) := ↥(periodicHigherEnergyGraph 1 1 T s)
private abbrev Y (T : ℝ) (s : ℕ) := ↥(Lp (periodicSobolevHn 1 1 s) 2 (μ T))

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The quantitative error comparison applies to any minimizer of the
exact Hilbert residual in the periodic trial space. -/
theorem norm_periodicFourierTime_minimizer_sub_le {T : ℝ} (hT : 0 ≤ T) (s N n : ℕ)
    (L : X T s →L[ℝ] Y T s) (hL : L.IsInvertible) {B : ℝ}
    (hB : ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Y T s) (F := X T s) L.inverse ≤ B)
    (f : Y T s) (w : X T s) :
    let E := periodicHilbertSourceEquiv 1 1 T s
    let W := periodicConformingFourierTimeSpace hT s N n
    (∀ v ∈ W, ‖E (L w-f)‖ ≤ ‖E (L v-f)‖) →
      ∀ v ∈ W, ‖L.inverse f - w‖ ≤ B * ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
        (E := X T s) (F := PeriodicHilbertSource 1 1 T s) (E.toContinuousLinearMap.comp L) *
        ‖L.inverse f-v‖ := by
  intro E W hm v hv
  let G := X T s
  let D := Y T s
  let S := PeriodicHilbertSource 1 1 T s
  exact @Analysis.norm_inverse_sub_le_of_chart_minimum G D S
    (inferInstanceAs (NormedAddCommGroup G)) (inferInstanceAs (NormedSpace ℝ G))
    (inferInstanceAs (NormedAddCommGroup D)) (inferInstanceAs (NormedSpace ℝ D))
    (inferInstanceAs (NormedAddCommGroup S)) (inferInstanceAs (NormedSpace ℝ S))
    L hL B hB E (norm_periodicHilbertSourceEquiv_symm_le 1 1 T s) f w v (hm v hv)

end
end DufetelleMath.MathematicalFinance
