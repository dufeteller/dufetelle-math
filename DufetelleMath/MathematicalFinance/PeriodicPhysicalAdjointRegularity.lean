/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentTimeContinuation
import DufetelleMath.MathematicalFinance.TangentPhysicalCoefficientTranslationBounds
import DufetelleMath.MathematicalFinance.PeriodicEnergyGraphTranslationNorm
import DufetelleMath.MathematicalFinance.PeriodicEnergyAdjointDifference
import DufetelleMath.MathematicalFinance.PeriodicBochnerSobolevDifference
import DufetelleMath.MathematicalFinance.PeriodicTerminalPayoffShift

/-! Spatial increments and one-order regularity for periodic physical terminal adjoints. -/

open MeasureTheory Set Filter LSV LSV.CommonMarginal
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace DufetelleMath.MathematicalFinance
noncomputable section

private abbrev V := ↥(periodicSobolevH1 1 1)
private abbrev Dual := V →L[ℝ] ℝ
private abbrev Z (T : ℝ) := ↥(periodicEnergyGraph 1 1 T)
private abbrev μ (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
private abbrev F (T : ℝ) := ↥(Lp Dual 2 (μ T))
private abbrev E := ↥(PeriodicRectangleL2 1 1)
private abbrev Cell := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

section
variable {P : Type*} [TopologicalSpace P] {T : ℝ}
    (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hc : Continuous (fun w : (P × ↥(Icc 0 T)) × Cell =>
      tangentCurrentCoefficientVector (d w.1) w.2.val))

set_option maxHeartbeats 400000 in
/-- The commutator bound applies to the actual bounded physical generator
path, including its endpoint extension. -/
theorem norm_tangentSpatialTimePath_translation_commutator_le
    (hT : 0 ≤ T) (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1)
    (p : P) (C B : ℝ≥0)
    (hC : ∀ a i z, ‖tangentCurrentCoefficientVector (d a) z i‖ ≤ C)
    (hB : ∀ a i, LipschitzWith B (fun z => tangentCurrentCoefficientVector (d a) z i))
    (c : ℝ × ℝ) (t : ℝ) (u : V) :
    let A : V →L[ℝ] Dual := tangentSpatialTimePath d hc hT p t
    ‖A (periodicUnitH1Translate c u) - periodicUnitDualTranslate c (A u)‖ ≤
      (2 * (3 + 6 * C) * B) * ‖c‖ * ‖u‖ := by
  intro A
  let a := (p,Analysis.clampTimeInterval hT t)
  let f (i : Fin 9) (z : ℝ × ℝ) := tangentCurrentCoefficientVector (d a) z i
  have hf (i : Fin 9) : PeriodicXY (f i) 1 1 :=
    tangentCurrentCoefficientVector_periodic (d a) (hx a) (hy a) i
  have he (i : Fin 9) : ∃ g : BoundedContinuousFunction (ℝ × ℝ) ℝ, (g : (ℝ × ℝ) → ℝ) = f i :=
    exists_bounded_periodic_coefficient zero_lt_one zero_lt_one
      (f i) (hB a i).continuous (hf i)
  choose b hb using he
  have eq : A = tangentSpatialOperatorFromCoefficients b := by
    change tangentSpatialTimePath d hc hT p t = _
    rw [tangentSpatialTimePath,Analysis.compactTimeOperatorPath_apply]
    change tangentSpatialOperatorFromCoefficients (tangentCoefficientPath d hc a) = _
    apply tangentSpatialOperatorFromCoefficients_congr_on_rectangle
    intro i z hz
    exact (tangentCoefficientPath_eq_on_rectangle d hc a i z hz).trans (congrFun (hb i) z).symm
  have hbP (i : Fin 9) : PeriodicXY (b i) 1 1 := (hb i).symm ▸ hf i
  have hbB (i : Fin 9) : LipschitzWith B (b i) := (hb i).symm ▸ hB a i
  have hbC (i : Fin 9) : ‖b i‖ ≤ C := by
    apply (BoundedContinuousFunction.norm_le (NNReal.coe_nonneg C)).mpr
    intro z
    rw [congrFun (hb i) z]
    exact hC a i z
  have hn := norm_tangentSpatialOperator_translation_commutator_le b hbP B C hbB hbC c u
  exact eq.symm ▸ hn

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The original physical parabolic generator changes at most linearly
under translation conjugation of its full weak graph. -/
theorem norm_tangentParabolicFamily_conjugate_sub_le
    (hT : 0 ≤ T) (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1)
    (p : P) (C B : ℝ≥0)
    (hC : ∀ a i z, ‖tangentCurrentCoefficientVector (d a) z i‖ ≤ C)
    (hB : ∀ a i, LipschitzWith B (fun z => tangentCurrentCoefficientVector (d a) z i))
    (c : ℝ × ℝ) :
    let L : Z T →L[ℝ] F T := tangentParabolicFamily d hc hT p
    let S : F T ≃L[ℝ] F T := periodicUnitEnergySourceTranslateEquiv T c
    let R : Z T ≃L[ℝ] Z T := periodicUnitEnergyGraphTranslateEquiv T c
    ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Z T) (F := F T)
      (S.toContinuousLinearMap.comp (L.comp R.symm.toContinuousLinearMap) - L) ≤
      (2 * (3 + 6 * C) * B) * ‖c‖ := by
  intro L S R
  let A := tangentSpatialTimePath d hc hT p
  let K := (2 * (3 + 6 * (C : ℝ)) * (B : ℝ)) * ‖c‖
  have hK : 0 ≤ K := by positivity
  have h (t : ℝ) (u : V) :
      ‖A t (periodicUnitH1Translate c u) - periodicUnitDualTranslate c (A t u)‖ ≤ K * ‖u‖ :=
    norm_tangentSpatialTimePath_translation_commutator_le d hc hT hx hy p C B hC hB c t u
  exact norm_periodicTimePathTranslation_conjugate_sub_le T c A K hK h

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 40000 in
/-- The weak terminal adjoint of the physical path has a genuine Bochner
H² lift when the payoff belongs to periodic H¹ and the primitive
data have jointly continuous spatial jets through order two. -/
theorem exists_tangentParabolicFamily_terminalAdjoint_H2
    [CompactSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    (hT : 0 ≤ T) (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity 2 d) (p : P)
    (hL : (tangentParabolicFamily d hc hT p).IsInvertible) (payoff : V) :
    let L : Z T →L[ℝ] F T := tangentParabolicFamily d hc hT p
    let u := periodicUnitEnergyAdjoint hT L (innerSL ℝ payoff.val.1)
    ∃ v : Lp (periodicSobolevHn 1 1 2) 2 (μ T),
      (periodicSobolevHnToH1 1 1 (by decide : 1 ≤ 2)).compLpL 2 (μ T) v = u := by
  intro L u
  let _ : LocallyCompactSpace (↥(Icc 0 T)) := (isClosed_Icc : IsClosed (Icc 0 T)).locallyCompactSpace
  obtain ⟨C,B,hC,hB⟩ := exists_uniform_tangentCurrentCoefficient_lipschitz d hx hy hd
  let k : ℝ := 2 * (3 + 6 * (C : ℝ)) * (B : ℝ)
  have hk : 0 ≤ k := by positivity
  refine exists_periodicUnitEnergyAdjoint_H2_of_operator_increment hT L hL payoff k hk fun ax δ => ?_
  exact norm_tangentParabolicFamily_conjugate_sub_le d hc hT hx hy p C B hC hB (unitRectangleAxisVector ax δ)

end
end
end DufetelleMath.MathematicalFinance
