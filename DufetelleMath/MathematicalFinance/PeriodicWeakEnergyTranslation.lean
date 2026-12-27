/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicSobolevTranslation
import DufetelleMath.MathematicalFinance.TangentSobolevCurrents
import Foundations.Analysis.ZeroTraceGraphTransport
import DufetelleMath.MathematicalFinance.PeriodicHigherEnergyDerivative
import DufetelleMath.MathematicalFinance.PeriodicEnergyBochnerAdjoint

/-! Spatial translation on the weak periodic energy graph. -/

open MeasureTheory Set LSV
open scoped InnerProductSpace ENNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev H₁ := ↥(periodicSobolevH1 1 1)
private abbrev H₂ := ↥(periodicSobolevHn 1 1 1)
private abbrev Dual := H₁ →L[ℝ] ℝ
private abbrev μ (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The periodic order-one index tuple and the original three-component
energy jet are isometrically equivalent. -/
def periodicUnitFirstJetEquiv : H₂ ≃ₗᵢ[ℝ] H₁ := by
  let J : H₂ →ₗᵢ[ℝ] H₁ :=
    { toLinearMap := (periodicSobolevHnToH1 1 1 (le_rfl : 1 ≤ 1)).toLinearMap
      norm_map' := norm_periodicSobolevHnToH1_one_eq }
  let _ : CompleteSpace H₂ := completeSpace_periodicSobolevHn 1 1 1
  have hc : IsClosed (range J) := J.isometry.isClosedEmbedding.isClosed_range
  have hs : range (smoothPeriodicSobolevLinearJet 1 1) ⊆ range J := by
    rintro _ ⟨f,rfl⟩
    exact ⟨smoothPeriodicHigherSobolevLinearMap 1 1 1 f,rfl⟩
  have hd := (denseRange_smoothPeriodicSobolevLinearJet 1 1).mono hs
  exact LinearIsometryEquiv.ofSurjective J (range_eq_univ.mp (hc.closure_eq.symm.trans hd.closure_eq))

/-- Shift the weak value jet by a physical vector on the unit cell. -/
def periodicUnitH1Translate (c : ℝ × ℝ) : H₁ ≃ₗᵢ[ℝ] H₁ :=
  periodicUnitFirstJetEquiv.symm.trans
    ((periodicSobolevHnTranslateEquiv zero_lt_one zero_lt_one 1 c).trans periodicUnitFirstJetEquiv)

theorem periodicUnitH1Translate_value (c : ℝ × ℝ) (u : H₁) :
    (periodicUnitH1Translate c u).val.1 =
      periodicRectangleRealTranslate zero_lt_one zero_lt_one (normalizedTorusPoint 1 1 c) u.val.1 := by
  let i : PeriodicDerivativeIndex 1 := ⟨(0,0), by simp⟩
  let z := periodicUnitFirstJetEquiv.symm u
  change (periodicSobolevHnTranslate zero_lt_one zero_lt_one 1 c z).val i = _
  rw [periodicSobolevHnTranslate_coordinate]
  have e : z.val i = u.val.1 :=
    congrArg (fun g : H₁ => g.val.1) (periodicUnitFirstJetEquiv.apply_symm_apply u)
  rw [e]

/-- Shift the dual energy source by pulling tests back with the inverse
translation. -/
def periodicUnitDualTranslate (c : ℝ × ℝ) : Dual →L[ℝ] Dual :=
  (ContinuousLinearMap.compL ℝ H₁ H₁ ℝ).flip (periodicUnitH1Translate c).symm.toContinuousLinearEquiv.toContinuousLinearMap

set_option maxHeartbeats 1000000 in
/-- The two derivative coordinates follow the same rectangle translation as the value. -/
theorem periodicUnitH1Translate_gradients (c : ℝ × ℝ) (u : H₁) :
    let P := periodicRectangleRealTranslate zero_lt_one zero_lt_one (normalizedTorusPoint 1 1 c)
    (periodicUnitH1Translate c u).val.2.1 = P u.val.2.1 ∧
      (periodicUnitH1Translate c u).val.2.2 = P u.val.2.2 := by
  intro P
  let i : PeriodicDerivativeIndex 1 := ⟨(1,0), by decide⟩
  let j : PeriodicDerivativeIndex 1 := ⟨(0,1), by decide⟩
  let z := periodicUnitFirstJetEquiv.symm u
  have ex : z.val i = u.val.2.1 :=
    congrArg (fun g : H₁ => g.val.2.1) (periodicUnitFirstJetEquiv.apply_symm_apply u)
  have ey : z.val j = u.val.2.2 :=
    congrArg (fun g : H₁ => g.val.2.2) (periodicUnitFirstJetEquiv.apply_symm_apply u)
  constructor
  · change (periodicSobolevHnTranslate zero_lt_one zero_lt_one 1 c z).val i = P u.val.2.1
    rw [periodicSobolevHnTranslate_coordinate,ex]
  · change (periodicSobolevHnTranslate zero_lt_one zero_lt_one 1 c z).val j = P u.val.2.2
    rw [periodicSobolevHnTranslate_coordinate,ey]

/-- Negative divergence is equivariant for physical translations of both currents. -/
theorem periodicUnitCurrentsNegativeDivergence_translate (c : ℝ × ℝ) (J K : PeriodicRectangleL2 1 1) :
    let P := periodicRectangleRealTranslate zero_lt_one zero_lt_one (normalizedTorusPoint 1 1 c)
    periodicUnitDualTranslate c (periodicCurrentsNegativeDivergence 1 1 (J,K)) =
      periodicCurrentsNegativeDivergence 1 1 (P J,P K) := by
  intro P
  let U := periodicUnitH1Translate c
  apply ContinuousLinearMap.ext
  intro v
  change periodicCurrentsNegativeDivergence 1 1 (J,K) (U.symm v) =
    periodicCurrentsNegativeDivergence 1 1 (P J,P K) v
  rw [periodicCurrentsNegativeDivergence_apply,periodicCurrentsNegativeDivergence_apply]
  have h := periodicUnitH1Translate_gradients c (U.symm v)
  have e := U.apply_symm_apply v
  change (U (U.symm v)).val.2.1 = P (U.symm v).val.2.1 ∧
    (U (U.symm v)).val.2.2 = P (U.symm v).val.2.2 at h
  rw [e] at h
  rw [h.1,h.2,P.inner_map_map,P.inner_map_map]

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The pivot mass pairing is equivariant under simultaneous translation
of the value field and its dual. -/
theorem periodicUnitSobolevMass_translate (c : ℝ × ℝ) :
    (periodicSobolevMass 1 1).comp (periodicUnitH1Translate c).toContinuousLinearEquiv.toContinuousLinearMap =
      (periodicUnitDualTranslate c).comp (periodicSobolevMass 1 1) := by
  let A := periodicUnitH1Translate c
  let P := periodicRectangleRealTranslate zero_lt_one zero_lt_one (normalizedTorusPoint 1 1 c)
  apply ContinuousLinearMap.ext
  intro g
  apply ContinuousLinearMap.ext
  intro v
  change periodicSobolevMass 1 1 (A g) v = periodicSobolevMass 1 1 g (A.symm v)
  rw [periodicSobolevMass_apply,periodicSobolevMass_apply,periodicUnitH1Translate_value]
  have hv : P (A.symm v).val.1 = v.val.1 :=
    (periodicUnitH1Translate_value c (A.symm v)).symm.trans
      (congrArg (fun u : H₁ => u.val.1) (A.apply_symm_apply v))
  rw [← hv]
  exact P.inner_map_map _ _

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Simultaneous translation of the value and derivative preserves the
weak graph's zero initial trace and primitive relation. -/
def periodicUnitEnergyGraphTranslate (T : ℝ) (c : ℝ × ℝ) :
    periodicEnergyGraph 1 1 T →L[ℝ] periodicEnergyGraph 1 1 T := by
  let A := (periodicUnitH1Translate c).toContinuousLinearEquiv.toContinuousLinearMap
  let D := periodicUnitDualTranslate c
  let M := periodicSobolevMass 1 1
  exact @Analysis.zeroTraceTimeGraphMap Dual
    (inferInstanceAs (NormedAddCommGroup Dual)) (inferInstanceAs (NormedSpace ℝ Dual))
    (μ T) inferInstance inferInstance H₁ H₁ Dual
    (inferInstanceAs (NormedAddCommGroup H₁)) (inferInstanceAs (NormedSpace ℝ H₁))
    (inferInstanceAs (NormedAddCommGroup H₁)) (inferInstanceAs (NormedSpace ℝ H₁))
    (inferInstanceAs (NormedAddCommGroup Dual)) (inferInstanceAs (NormedSpace ℝ Dual))
    inferInstance inferInstance M M 0 A D (periodicUnitSobolevMass_translate c)

private theorem periodicUnitH1Translate_neg_apply (c : ℝ × ℝ) (u : H₁) :
    periodicUnitH1Translate c (periodicUnitH1Translate (-c) u) = u := by
  let J := periodicUnitFirstJetEquiv
  let P := periodicSobolevHnTranslateEquiv zero_lt_one zero_lt_one 1 c
  let Q := periodicSobolevHnTranslateEquiv zero_lt_one zero_lt_one 1 (-c)
  change J (P (J.symm (J (Q (J.symm u))))) = u
  rw [J.symm_apply_apply,show P (Q (J.symm u)) = J.symm u from
    periodicSobolevHnTranslate_neg_apply zero_lt_one zero_lt_one 1 c _,J.apply_symm_apply]

private theorem periodicUnitH1Translate_symm_apply (c : ℝ × ℝ) (u : H₁) :
    (periodicUnitH1Translate c).symm u = periodicUnitH1Translate (-c) u :=
  (periodicUnitH1Translate c).injective ((periodicUnitH1Translate c).apply_symm_apply u |>.trans
    (periodicUnitH1Translate_neg_apply c u).symm)

private theorem periodicUnitDualTranslate_neg_apply (c : ℝ × ℝ) (f : Dual) :
    periodicUnitDualTranslate c (periodicUnitDualTranslate (-c) f) = f := by
  apply ContinuousLinearMap.ext
  intro u
  change f ((periodicUnitH1Translate (-c)).symm ((periodicUnitH1Translate c).symm u)) = f u
  rw [periodicUnitH1Translate_symm_apply,periodicUnitH1Translate_symm_apply,neg_neg,
    periodicUnitH1Translate_neg_apply]

/-- The dual shift is invertible, with the opposite test pullback as inverse. -/
def periodicUnitDualTranslateEquiv (c : ℝ × ℝ) : Dual ≃L[ℝ] Dual :=
  ContinuousLinearEquiv.equivOfInverse (periodicUnitDualTranslate c) (periodicUnitDualTranslate (-c))
    (fun f => by simpa only [neg_neg] using periodicUnitDualTranslate_neg_apply (-c) f)
    (fun f => periodicUnitDualTranslate_neg_apply c f)

private abbrev Z (T : ℝ) := ↥(periodicEnergyGraph 1 1 T)

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 160000 in
private theorem periodicUnitEnergyGraphTranslate_neg_apply {T : ℝ} (c : ℝ × ℝ) (u : Z T) :
    periodicUnitEnergyGraphTranslate T c (periodicUnitEnergyGraphTranslate T (-c) u) = u := by
  let A (v : ℝ × ℝ) : H₁ →L[ℝ] H₁ := (periodicUnitH1Translate v).toContinuousLinearEquiv.toContinuousLinearMap
  let D := periodicUnitDualTranslate
  exact @Analysis.zeroTraceTimeGraphMap_leftInverse H₁ Dual
    (inferInstanceAs (NormedAddCommGroup H₁)) (inferInstanceAs (NormedSpace ℝ H₁))
    (inferInstanceAs (NormedAddCommGroup Dual)) (inferInstanceAs (NormedSpace ℝ Dual))
    (inferInstanceAs (CompleteSpace Dual)) (μ T) inferInstance inferInstance
    (periodicSobolevMass 1 1) 0 (A c) (A (-c)) (D c) (D (-c))
    (periodicUnitSobolevMass_translate c) (periodicUnitSobolevMass_translate (-c))
    (periodicUnitH1Translate_neg_apply c) (periodicUnitDualTranslate_neg_apply c) u

/-- The weak parabolic graph admits the invertible spatial shift, with
simultaneous transformations of the value and dual rate. -/
def periodicUnitEnergyGraphTranslateEquiv (T : ℝ) (c : ℝ × ℝ) : Z T ≃L[ℝ] Z T :=
  ContinuousLinearEquiv.equivOfInverse (periodicUnitEnergyGraphTranslate T c) (periodicUnitEnergyGraphTranslate T (-c))
    (fun u => by simpa only [neg_neg] using @periodicUnitEnergyGraphTranslate_neg_apply T (-c) u)
    (fun u => periodicUnitEnergyGraphTranslate_neg_apply c u)

private abbrev E := ↥(PeriodicRectangleL2 1 1)

set_option maxHeartbeats 3400000 in
set_option synthInstance.maxHeartbeats 210000 in
/-- The translation on the weak graph and on the terminal pivot value
commute under terminal trace. -/
theorem periodicUnitEnergyTerminalTrace_translate {T : ℝ} (hT : 0 ≤ T) (c : ℝ × ℝ) (u : Z T) :
    periodicEnergyTerminalTrace zero_lt_one zero_lt_one hT (periodicUnitEnergyGraphTranslate T c u) =
      periodicRectangleRealTranslate zero_lt_one zero_lt_one (normalizedTorusPoint 1 1 c)
        (periodicEnergyTerminalTrace zero_lt_one zero_lt_one hT u) := by
  let tr : Z T →L[ℝ] C(↥(Icc 0 T),E) :=
    (exists_periodicEnergyGraph_bounded_trace (x := 1) (y := 1) zero_lt_one zero_lt_one hT).choose
  let v := periodicUnitEnergyGraphTranslate T c u
  let S := periodicRectangleRealTranslate zero_lt_one zero_lt_one (normalizedTorusPoint 1 1 c)
  let z : C(↥(Icc 0 T), E) := ⟨fun t => S (tr u t), S.continuous.comp (tr u).continuous⟩
  have hspec (w : Z T) :
      tr w ⟨0,left_mem_Icc.mpr hT⟩ = 0 ∧
      (fun t => tr w (Analysis.clampTimeInterval hT t)) =ᵐ[μ T] fun t => (w.val.1 t).val.1 :=
    (exists_periodicEnergyGraph_bounded_trace (x := 1) (y := 1) zero_lt_one zero_lt_one hT).choose_spec w
  have hzero : tr v ⟨0,left_mem_Icc.mpr hT⟩ = z ⟨0,left_mem_Icc.mpr hT⟩ :=
    (hspec v).1.trans (((congrArg S (hspec u).1).trans (map_zero S)).symm)
  have ha : v.val.1 =ᵐ[μ T] fun t => periodicUnitH1Translate c (u.val.1 t) :=
    ContinuousLinearMap.coeFn_compLpL (𝕜 := ℝ) (𝕜' := ℝ) (E := H₁) (F := H₁) (p := 2)
      (periodicUnitH1Translate c).toContinuousLinearEquiv.toContinuousLinearMap u.val.1
  have hb : (fun t => (v.val.1 t).val.1) =ᵐ[μ T] fun t => S ((u.val.1 t).val.1) :=
    ha.mono fun t ht => (congrArg (fun w : H₁ => w.val.1) ht).trans
      (periodicUnitH1Translate_value c (u.val.1 t))
  have he : (fun t => tr v (Analysis.clampTimeInterval hT t)) =ᵐ[μ T]
      fun t => z (Analysis.clampTimeInterval hT t) :=
    (hspec v).2.trans (hb.trans ((hspec u).2.symm.fun_comp S))
  have htrace := @Analysis.eq_of_ae_eq_clamped_of_eq_initial E
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
    T hT (tr v) z hzero he
  exact DFunLike.congr_fun htrace ⟨T,right_mem_Icc.mpr hT⟩

private abbrev Y (T : ℝ) := ↥(Lp Dual 2 (μ T))

/-- Translation of Bochner sources is the pointwise translation of
their energy-dual values. -/
def periodicUnitEnergySourceTranslateEquiv (T : ℝ) (c : ℝ × ℝ) : Y T ≃L[ℝ] Y T :=
  Analysis.bochnerContinuousLinearEquiv (periodicUnitDualTranslateEquiv c) 2 (μ T)

set_option maxHeartbeats 1800000 in
private theorem periodicUnitEnergySourceTranslateEquiv_symm_pullback (T : ℝ) (c : ℝ × ℝ) :
    (periodicUnitEnergySourceTranslateEquiv T c).symm.toContinuousLinearMap =
      Analysis.bochnerAdjointPullback (μ := μ T) (periodicUnitH1Translate c).toContinuousLinearEquiv.toContinuousLinearMap := by
  let A := (periodicUnitH1Translate c).toContinuousLinearEquiv.toContinuousLinearMap
  have h : periodicUnitDualTranslate (-c) = (ContinuousLinearMap.compL ℝ H₁ H₁ ℝ).flip A := by
    apply ContinuousLinearMap.ext
    intro f
    apply ContinuousLinearMap.ext
    intro u
    change f ((periodicUnitH1Translate (-c)).symm u) = f (periodicUnitH1Translate c u)
    rw [periodicUnitH1Translate_symm_apply,neg_neg]
  exact congrArg (fun D : Dual →L[ℝ] Dual => ContinuousLinearMap.compLpL (𝕜 := ℝ) (𝕜' := ℝ)
    (E := Dual) (F := Dual) 2 (μ T) D) h

/-- The invertible translation on the terminal pivot L² value. -/
def periodicUnitPivotTranslateEquiv (c : ℝ × ℝ) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.ofSurjective
    (periodicRectangleRealTranslate zero_lt_one zero_lt_one (normalizedTorusPoint 1 1 c))
    (fun u => ⟨periodicRectangleRealTranslate zero_lt_one zero_lt_one (normalizedTorusPoint 1 1 (-c)) u,
      periodicRectangleRealTranslate_neg_apply zero_lt_one zero_lt_one c u⟩)

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The terminal pivot payoff viewed as a functional on the weak Bochner source. -/
def periodicUnitEnergyTerminalDual {T : ℝ} (hT : 0 ≤ T)
    (L : Z T →L[ℝ] Y T) (Φ : E →L[ℝ] ℝ) : Y T →L[ℝ] ℝ :=
  @Analysis.terminalTraceTransposition (Z T) (Y T) E
    (inferInstanceAs (NormedAddCommGroup (Z T))) (inferInstanceAs (NormedSpace ℝ (Z T)))
    (inferInstanceAs (NormedAddCommGroup (Y T))) (inferInstanceAs (NormedSpace ℝ (Y T)))
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
    L (periodicEnergyTerminalTrace zero_lt_one zero_lt_one hT) Φ

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The source adjoint of the conjugated weak equation is the pullback
of the original source adjoint by the physical value translation. -/
theorem periodicUnitEnergyTerminalAdjoint_translate {T : ℝ} (hT : 0 ≤ T) (c : ℝ × ℝ)
    (L : Z T →L[ℝ] Y T) (hL : L.IsInvertible) (Φ : E →L[ℝ] ℝ) :
    let A := periodicUnitEnergyGraphTranslateEquiv T c
    let B := periodicUnitEnergySourceTranslateEquiv T c
    let P := periodicUnitPivotTranslateEquiv c
    let K := B.toContinuousLinearMap.comp (L.comp A.symm.toContinuousLinearMap)
    periodicUnitEnergyTerminalDual hT K (Φ.comp P.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      (periodicUnitEnergyTerminalDual hT L Φ).comp
        (Analysis.bochnerAdjointPullback (μ := μ T) (periodicUnitH1Translate c).toContinuousLinearEquiv.toContinuousLinearMap) := by
  intro A B P K
  let tr := periodicEnergyTerminalTrace zero_lt_one zero_lt_one hT
  have ht (z : Z T) : tr (A z) = P (tr z) := periodicUnitEnergyTerminalTrace_translate hT c z
  have h := @Analysis.terminalTraceTransposition_conjugate (Z T) (Y T) E
    (inferInstanceAs (NormedAddCommGroup (Z T))) (inferInstanceAs (NormedSpace ℝ (Z T)))
    (inferInstanceAs (NormedAddCommGroup (Y T))) (inferInstanceAs (NormedSpace ℝ (Y T)))
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
    L hL tr Φ A B P.toContinuousLinearEquiv ht
  have he := periodicUnitEnergySourceTranslateEquiv_symm_pullback T c
  change B.symm.toContinuousLinearMap = _ at he
  rw [← he]
  exact h

end
end DufetelleMath.MathematicalFinance
