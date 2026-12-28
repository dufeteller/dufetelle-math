/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicWeakEnergyTranslation
import Foundations.Analysis.TimeEnergyOperator

/-! Norm control of the translations on the weak energy graph. -/

open MeasureTheory Set LSV
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance
noncomputable section

private abbrev H := ↥(periodicSobolevH1 1 1)
private abbrev Dual := H →L[ℝ] ℝ
private abbrev Z (T : ℝ) := ↥(periodicEnergyGraph 1 1 T)
private abbrev μ (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
private abbrev F (T : ℝ) := ↥(Lp Dual 2 (μ T))

local instance : NormedSpace ℝ Dual := ContinuousLinearMap.toNormedSpace

/-- Pullback by the spatial isometry contracts the energy dual norm. -/
theorem norm_periodicUnitDualTranslate_apply_le (c : ℝ × ℝ) (f : Dual) :
    ‖periodicUnitDualTranslate c f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro u
  change ‖f ((periodicUnitH1Translate c).symm u)‖ ≤ ‖f‖ * ‖u‖
  exact (ContinuousLinearMap.le_opNorm f _).trans_eq
    (congrArg (‖f‖ * ·) ((periodicUnitH1Translate c).symm.norm_map u))

set_option maxHeartbeats 950000 in
/-- The inverse graph translation contracts the first Bochner coordinate
relative to the norm of the full original graph. -/
theorem norm_periodicUnitEnergyGraphTranslateEquiv_symm_value_le (T : ℝ) (c : ℝ × ℝ) (u : Z T) :
    ‖((periodicUnitEnergyGraphTranslateEquiv T c).symm u).val.1‖ ≤ ‖u‖ := by
  let A := (periodicUnitH1Translate (-c)).toContinuousLinearEquiv.toContinuousLinearMap
  have ha : ‖A.compLpL 2 (μ T) u.val.1‖ ≤ ‖u.val.1‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [A.coeFn_compLpL (p := 2) u.val.1] with t ht
    rw [ht]
    exact ((periodicUnitH1Translate (-c)).norm_map (u.val.1 t)).le
  change ‖A.compLpL 2 (μ T) u.val.1‖ ≤ ‖u.val‖
  exact ha.trans (norm_fst_le u.val)

private theorem norm_conjugate_sub_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X ≃L[ℝ] X) (B : Y ≃L[ℝ] Y) (L : X →L[ℝ] Y) {K : ℝ} (hK : 0 ≤ K)
    (s : X → ℝ) (hA : ∀ u, s (A.symm u) ≤ ‖u‖)
    (h : ∀ u, ‖L (A u) - B (L u)‖ ≤ K * s u) :
    ‖B.toContinuousLinearMap.comp (L.comp A.symm.toContinuousLinearMap) - L‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro u
  have hl := h (A.symm u)
  rw [A.apply_symm_apply] at hl
  change ‖B (L (A.symm u)) - L u‖ ≤ K * ‖u‖
  rw [norm_sub_rev]
  exact hl.trans (mul_le_mul_of_nonneg_left (hA u) hK)

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 18000 in
/-- A bound on the weak time-operator commutator gives the same operator
norm bound on the difference between the conjugated and original operators. -/
theorem norm_periodicUnitEnergyGraph_conjugate_sub_le (T : ℝ) (c : ℝ × ℝ)
    (L : Z T →L[ℝ] F T) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u : Z T, ‖L (periodicUnitEnergyGraphTranslate T c u) -
      periodicUnitEnergySourceTranslateEquiv T c (L u)‖ ≤ K * ‖u.val.1‖) :
    ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Z T) (F := F T)
      ((periodicUnitEnergySourceTranslateEquiv T c).toContinuousLinearMap.comp
        (L.comp (periodicUnitEnergyGraphTranslateEquiv T c).symm.toContinuousLinearMap) - L) ≤ K := by
  let A : Z T ≃L[ℝ] Z T := periodicUnitEnergyGraphTranslateEquiv T c
  let B : F T ≃L[ℝ] F T := periodicUnitEnergySourceTranslateEquiv T c
  exact @norm_conjugate_sub_le (Z T) (F T)
    (inferInstanceAs (NormedAddCommGroup (Z T))) (inferInstanceAs (NormedSpace ℝ (Z T)))
    (inferInstanceAs (NormedAddCommGroup (F T))) (inferInstanceAs (NormedSpace ℝ (F T)))
    A B L K hK (fun u => ‖u.val.1‖) (norm_periodicUnitEnergyGraphTranslateEquiv_symm_value_le T c) h

private abbrev V := H

local instance graphTranslationSpatialFormNorm : NormedAddCommGroup (V →L[ℝ] Dual) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ V Dual
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 36000 in
/-- A slice-wise translation estimate of the spatial form gives the
same operator bound on the weak parabolic graph. -/
theorem norm_periodicTimePathTranslation_conjugate_sub_le (T : ℝ) (c : ℝ × ℝ)
    (A : BoundedContinuousFunction ℝ (V →L[ℝ] Dual)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ t : ℝ, ∀ u : V, ‖A t (periodicUnitH1Translate c u) - periodicUnitDualTranslate c (A t u)‖ ≤ K * ‖u‖) :
    let L : Z T →L[ℝ] F T := @Analysis.timeEnergyOperatorPath V Dual
      (inferInstanceAs (NormedAddCommGroup V)) (inferInstanceAs (NormedSpace ℝ V))
      (inferInstanceAs (NormedAddCommGroup Dual)) (inferInstanceAs (NormedSpace ℝ Dual))
      (μ T) inferInstance inferInstance (periodicSobolevMass 1 1) 0 A
    ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Z T) (F := F T)
      ((periodicUnitEnergySourceTranslateEquiv T c).toContinuousLinearMap.comp
        (L.comp (periodicUnitEnergyGraphTranslateEquiv T c).symm.toContinuousLinearMap) - L) ≤ K := by
  intro L
  let S : V →L[ℝ] V := (periodicUnitH1Translate c).toContinuousLinearEquiv.toContinuousLinearMap
  let Q : Dual →L[ℝ] Dual := periodicUnitDualTranslate c
  let J : V →L[ℝ] Dual := periodicSobolevMass 1 1
  let I : V →L[ℝ] V := ContinuousLinearMap.id ℝ V
  refine norm_periodicUnitEnergyGraph_conjugate_sub_le T c L hK fun u => ?_
  have he : I.compLpL 2 (μ T) u.val.1 = u.val.1 := Lp.ext (I.coeFn_compLpL _)
  have hx : ∀ᵐ t ∂μ T, ∀ u : V, ‖A t (S u) - Q (A t u)‖ ≤ K * ‖I u‖ := ae_of_all _ h
  have hb := @Analysis.norm_timeEnergyOperatorPath_commutator_le V Dual
    (inferInstanceAs (NormedAddCommGroup V)) (inferInstanceAs (NormedSpace ℝ V))
    (inferInstanceAs (NormedAddCommGroup Dual)) (inferInstanceAs (NormedSpace ℝ Dual))
    (μ T) inferInstance inferInstance V Dual
    (inferInstanceAs (NormedAddCommGroup V)) (inferInstanceAs (NormedSpace ℝ V))
    (inferInstanceAs (NormedAddCommGroup Dual)) (inferInstanceAs (NormedSpace ℝ Dual))
    inferInstance inferInstance V inferInstance inferInstance J J 0 A A S Q
    (periodicUnitSobolevMass_translate c) I K hK hx u
  exact hb.trans_eq (congrArg (fun y : Lp V 2 (μ T) => K * ‖y‖) he)

end
end DufetelleMath.MathematicalFinance
