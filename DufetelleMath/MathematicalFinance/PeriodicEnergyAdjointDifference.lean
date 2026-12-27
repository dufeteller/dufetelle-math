/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicTerminalPayoffShift

/-! Spatial increments of the actual weak Bochner terminal adjoint. -/

open MeasureTheory Set LSV
open scoped ENNReal InnerProductSpace

namespace DufetelleMath.Analysis

noncomputable section

variable {A Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A pullback on continuous linear forms does not amplify the spatial
operator norm when lifted to Bochner time. -/
theorem norm_bochnerAdjointPullback_le (P : A →L[ℝ] A) :
    ‖bochnerAdjointPullback (μ := μ) P‖ ≤ ‖P‖ := by
  let Q := (ContinuousLinearMap.compL ℝ A A ℝ).flip P
  have hQ : ‖Q‖ ≤ ‖P‖ := ContinuousLinearMap.opNorm_le_bound Q (norm_nonneg P) fun f =>
    (ContinuousLinearMap.opNorm_comp_le f P).trans_eq (mul_comm _ _)
  exact (Q.norm_compLpL_le (p := 2) (μ := μ)).trans hQ

variable {W X V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem norm_bochnerAdjoint_increment_le (e : A ≃L[ℝ] W)
    (L K : X →L[ℝ] Lp (A →L[ℝ] ℝ) 2 μ) (hL : L.IsInvertible) (hK : K.IsInvertible)
    (tr : X →L[ℝ] V) (Φ Ψ : V →L[ℝ] ℝ) (P : A →L[ℝ] A)
    (hP : ‖P‖ ≤ 1)
    (hTransport : terminalTraceTransposition K tr Ψ =
      (terminalTraceTransposition L tr Φ).comp (bochnerAdjointPullback P))
    (δ C₁ C₂ D : ℝ) (hδ : 0 ≤ δ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hD : ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ ≤ D)
    (h₁ : ‖Ψ - Φ‖ ≤ C₁ * δ) (h₂ : ‖K - L‖ ≤ C₂ * δ) :
    let a := terminalTraceTransposition L tr Φ
    let u := bochnerDualRepresentative e a
    ‖P.compLpL 2 μ u - u‖ ≤ D * ((C₁ * ‖tr‖ + ‖a‖ * C₂) * ‖L.inverse‖) * δ := by
  intro a u
  have h₃ : ‖terminalTraceTransposition K tr Ψ‖ ≤ ‖a‖ := by
    rw [hTransport]
    exact (ContinuousLinearMap.opNorm_comp_le a _).trans
      ((mul_le_mul_of_nonneg_left ((norm_bochnerAdjointPullback_le (μ := μ) P).trans hP)
        (norm_nonneg a)).trans_eq (mul_one _))
  have h := norm_bochnerTerminalAdjoint_transport_sub_le_linear e L K hL hK tr Φ Ψ P hTransport δ
    (by simpa only [abs_of_nonneg hδ] using h₁) (by simpa only [abs_of_nonneg hδ] using h₂) h₃
  simp only [abs_of_nonneg hδ] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by positivity)) hδ)

end
end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance
noncomputable section

private abbrev H := ↥(periodicSobolevH1 1 1)
private abbrev W := ↥(periodicFirstJetHilbert 1 1)
private abbrev E := ↥(PeriodicRectangleL2 1 1)
private abbrev Z (T : ℝ) := ↥(periodicEnergyGraph 1 1 T)
private abbrev μ (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
private abbrev F (T : ℝ) := ↥(Lp (H →L[ℝ] ℝ) 2 (μ T))

local instance : CompleteSpace W := completeSpace_periodicFirstJetHilbert 1 1

/-- The unique weak adjoint in the original periodic Bochner H¹ norm. -/
def periodicUnitEnergyAdjoint {T : ℝ} (hT : 0 ≤ T)
    (L : Z T →L[ℝ] F T) (Φ : E →L[ℝ] ℝ) : Lp H 2 (μ T) :=
  @Analysis.bochnerDualRepresentative H W
    (inferInstanceAs (NormedAddCommGroup H)) (inferInstanceAs (NormedSpace ℝ H))
    (inferInstanceAs (NormedAddCommGroup W)) (inferInstanceAs (InnerProductSpace ℝ W))
    (completeSpace_periodicFirstJetHilbert 1 1) ℝ inferInstance (μ T)
    (periodicFirstJetHilbertEquiv 1 1) (periodicUnitEnergyTerminalDual hT L Φ)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 40000 in
/-- The canonical weak Bochner adjoint gives the exact terminal payoff
by integrating the original source pairing. -/
theorem periodicUnitEnergyAdjoint_pair {T : ℝ} (hT : 0 ≤ T) (L : Z T →L[ℝ] F T)
    (hL : L.IsInvertible) (Φ : E →L[ℝ] ℝ) (z : Z T) :
    (∫ t, (L z) t (periodicUnitEnergyAdjoint hT L Φ t) ∂μ T) =
      Φ (periodicEnergyTerminalTrace zero_lt_one zero_lt_one hT z) := by
  let tr := periodicEnergyTerminalTrace zero_lt_one zero_lt_one hT
  let a := periodicUnitEnergyTerminalDual hT L Φ
  let e := periodicFirstJetHilbertEquiv 1 1
  have h := @Analysis.bochnerDualRepresentative_pair H W
    (inferInstanceAs (NormedAddCommGroup H)) (inferInstanceAs (NormedSpace ℝ H))
    (inferInstanceAs (NormedAddCommGroup W)) (inferInstanceAs (InnerProductSpace ℝ W))
    (completeSpace_periodicFirstJetHilbert 1 1) ℝ inferInstance (μ T) e a (L z)
  have ha := (@Analysis.terminalTraceTransposition_spec (Z T) (F T) E
    (inferInstanceAs (NormedAddCommGroup (Z T))) (inferInstanceAs (NormedSpace ℝ (Z T)))
    (inferInstanceAs (NormedAddCommGroup (F T))) (inferInstanceAs (NormedSpace ℝ (F T)))
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
    L hL tr Φ).1 z
  exact h.symm.trans ha

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 30000 in
/-- If the translated payoff and conjugate generator have linear spatial
increments, so does the actual terminal adjoint in periodic Bochner H¹. -/
theorem norm_periodicUnitEnergyAdjoint_translate_sub_le
    {T : ℝ} (hT : 0 ≤ T) (L : Z T →L[ℝ] F T) (hL : L.IsInvertible)
    (Φ : E →L[ℝ] ℝ) (c : ℝ × ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h₁ : ‖Φ.comp (periodicUnitPivotTranslateEquiv c).symm.toContinuousLinearEquiv.toContinuousLinearMap - Φ‖ ≤
      C₁ * ‖c‖)
    (h₂ : ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Z T) (F := F T)
      ((periodicUnitEnergySourceTranslateEquiv T c).toContinuousLinearMap.comp
        (L.comp (periodicUnitEnergyGraphTranslateEquiv T c).symm.toContinuousLinearMap) - L) ≤ C₂ * ‖c‖) :
    let P := (periodicUnitH1Translate c).toContinuousLinearEquiv.toContinuousLinearMap
    let tr := periodicEnergyTerminalTrace zero_lt_one zero_lt_one hT
    let u := periodicUnitEnergyAdjoint hT L Φ
    let trNorm := ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Z T) (F := E) tr
    let inverseNorm := ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := F T) (F := Z T) L.inverse
    ‖P.compLpL 2 (μ T) u - u‖ ≤
      (Real.sqrt 3 * ((C₁ * trNorm + ‖periodicUnitEnergyTerminalDual hT L Φ‖ * C₂) * inverseNorm)) * ‖c‖ := by
  intro P tr u trNorm inverseNorm
  let A := periodicUnitEnergyGraphTranslateEquiv T c
  let B := periodicUnitEnergySourceTranslateEquiv T c
  let K := B.toContinuousLinearMap.comp (L.comp A.symm.toContinuousLinearMap)
  let Ψ := Φ.comp (periodicUnitPivotTranslateEquiv c).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let e := periodicFirstJetHilbertEquiv 1 1
  let a := periodicUnitEnergyTerminalDual hT L Φ
  have hK : K.IsInvertible :=
    (ContinuousLinearMap.isInvertible_equiv_comp (e := B)).mpr
      ((ContinuousLinearMap.isInvertible_comp_equiv (e := A.symm)).mpr hL)
  have hTransport : periodicUnitEnergyTerminalDual hT K Ψ =
      a.comp (Analysis.bochnerAdjointPullback (μ := μ T) P) :=
    periodicUnitEnergyTerminalAdjoint_translate hT c L hL Φ
  have hnP : ‖P‖ ≤ 1 := (periodicUnitH1Translate c).toLinearIsometry.norm_toContinuousLinearMap_le
  have he₁ : ‖e.symm.toContinuousLinearMap‖ ≤ 1 := norm_periodicFirstJetHilbertEquiv_symm_le 1 1
  have he₂ : ‖e.toContinuousLinearMap‖ ≤ Real.sqrt 3 := norm_periodicFirstJetHilbertEquiv_le 1 1
  have he := (mul_le_mul he₁ he₂ (norm_nonneg e.toContinuousLinearMap) zero_le_one).trans_eq (one_mul _)
  exact @Analysis.norm_bochnerAdjoint_increment_le H ℝ inferInstance (μ T)
    (inferInstanceAs (NormedAddCommGroup H)) (inferInstanceAs (NormedSpace ℝ H)) W (Z T) E
    (inferInstanceAs (NormedAddCommGroup W)) (inferInstanceAs (InnerProductSpace ℝ W))
    (completeSpace_periodicFirstJetHilbert 1 1)
    (inferInstanceAs (NormedAddCommGroup (Z T))) (inferInstanceAs (NormedSpace ℝ (Z T)))
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
    e L K hL hK tr Φ Ψ P hnP hTransport ‖c‖ C₁ C₂ (Real.sqrt 3) (norm_nonneg c) hC₁ hC₂ he h₁ h₂

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 40000 in
/-- An invertible weak operator has a Bochner H² terminal adjoint when
its axial conjugates vary linearly in operator norm. -/
theorem exists_periodicUnitEnergyAdjoint_H2_of_operator_increment
    {T : ℝ} (hT : 0 ≤ T) (L : Z T →L[ℝ] F T) (hL : L.IsInvertible) (payoff : H)
    (k : ℝ) (hk : 0 ≤ k)
    (hLShift : ∀ ax δ,
      let c := unitRectangleAxisVector ax δ
      ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Z T) (F := F T)
        ((periodicUnitEnergySourceTranslateEquiv T c).toContinuousLinearMap.comp
          (L.comp (periodicUnitEnergyGraphTranslateEquiv T c).symm.toContinuousLinearMap) - L) ≤ k * ‖c‖) :
    let u := periodicUnitEnergyAdjoint hT L (innerSL ℝ payoff.val.1)
    ∃ v : Lp (periodicSobolevHn 1 1 2) 2 (μ T),
      (periodicSobolevHnToH1 1 1 (by decide : 1 ≤ 2)).compLpL 2 (μ T) v = u := by
  intro u
  let Φ := innerSL ℝ payoff.val.1
  let tr := periodicEnergyTerminalTrace zero_lt_one zero_lt_one hT
  let trNorm := ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Z T) (F := E) tr
  let inverseNorm := ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := F T) (F := Z T) L.inverse
  let A : ℝ := Real.sqrt 3 * ((‖payoff‖ * trNorm + ‖periodicUnitEnergyTerminalDual hT L Φ‖ * k) * inverseNorm)
  refine exists_periodicWeakBochnerH2_of_differenceBound (μ T) u A (fun ax => ?_)
  refine Filter.Eventually.of_forall fun δ => ?_
  let c := unitRectangleAxisVector ax δ
  have e : ‖c‖ = |δ| := by
    by_cases hx : ax = 0 <;> simp [c,unitRectangleAxisVector,hx,Prod.norm_def,Real.norm_eq_abs]
  have h := norm_periodicUnitEnergyAdjoint_translate_sub_le hT L hL Φ c
    (norm_nonneg payoff) hk
    ((norm_periodicH1TerminalPayoff_axis_functional_sub_le payoff ax δ).trans_eq
      (by rw [e,Real.norm_eq_abs,mul_comm]))
    (hLShift ax δ)
  change _ ≤ A * ‖c‖ at h
  rw [e] at h
  exact h

end
end DufetelleMath.MathematicalFinance
