/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicShortTimeDataExtension
import DufetelleMath.MathematicalFinance.PeriodicPhysicalAdmissibility

/-! Physical positivity for the native short state and coefficient increments. -/

open Set

namespace DufetelleMath.MathematicalFinance

private abbrev Z {T : ℝ} (hT : 0 ≤ T) (s : ℕ) := PeriodicSobolevTimeAlgebra hT s
private noncomputable abbrev X {T : ℝ} (hT : 0 ≤ T) (s : ℕ) :=
  periodicRenormalizedHigherEnergyGraph hT s
private noncomputable abbrev D (T : ℝ) (s : ℕ) := PeriodicContinuousDataIncrements T s
private abbrev Cell (T : ℝ) := ↥(Icc 0 T) × PeriodicUnitCell

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 165000 in
set_option backward.isDefEq.respectTransparency false in
/-- The auxiliary half-margin transfers to the shorter physical fields
assembled from the restricted state and its native short data. -/
theorem periodicShortTimeIncrements_eval_admissible
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) {s : ℕ} [Fact (4 ≤ s)]
    (p a v ρ η : Z (hτ.trans hτT) s) {m : ℝ} (hm : 0 < m)
    (hmargin : ∀ tx : Cell T,
      let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
      m ≤ ev p ∧ m ≤ ev a ∧ m ≤ ev v ∧ m ≤ ev η ∧ |ev ρ| ≤ 1-m)
    (u : X (hτ.trans hτT) s) (d : D τ s)
    (hz : ‖u‖ + (periodicContinuousDataScale T s / periodicContinuousDataScale τ s) * ‖d‖ ≤ m/2)
    (tx : Cell τ) :
    let L : Z (hτ.trans hτT) s →ₐ[ℝ] Z hτ s := periodicTimeAlgebraInitialRestriction hτT
    let Kτ : D τ s →L[ℝ] Fin 5 → Z hτ s := periodicContinuousDataCoordinates
    let zτ : PeriodicStateDataIncrements hτ s (D τ s) :=
      WithLp.toLp 1 (periodicRenormalizedInitialGraphRestriction hτT s u,d)
    let δτ := periodicSumNormIncrements Kτ zτ
    let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
    0 < ev (L p + δτ 0) ∧ 0 < ev (L a + δτ 1) ∧ 0 < ev (L v + δτ 2) ∧
      0 < ev (L η + δτ 4) ∧ |ev (L ρ + δτ 3)| < 1 := by
  intro L Kτ zτ δτ ev
  let K : D T s →L[ℝ] Fin 5 → Z (hτ.trans hτT) s := periodicContinuousDataCoordinates
  let z : PeriodicStateDataIncrements (hτ.trans hτT) s (D T s) :=
    WithLp.toLp 1 (u, periodicEncodedInitialExtension hτ T s d)
  let δ : Fin 6 → Z (hτ.trans hτT) s := periodicSumNormIncrements K z
  let tx₀ : Cell T := (periodicShortTimeInclusion hτT tx.1, tx.2)
  let ev₀ := PeriodicSobolevTimeAlgebra.evalAlgHom (hT := hτ.trans hτT) (s := s) tx₀
  have hK (e : D T s) : ‖K e‖ ≤ ‖e‖ :=
    norm_periodicContinuousDataCoordinates_apply_le (hT := hτ.trans hτT) e
  have hzn : ‖z‖ ≤ m/2 := by
    have hn : ‖z‖ = ‖u‖ + ‖periodicEncodedInitialExtension hτ T s d‖ :=
      WithLp.prod_norm_eq_of_L1 z
    exact (hn.trans (congrArg (‖u‖ + ·)
      (norm_periodicEncodedInitialExtension hτ hτT d))).trans_le hz
  have hδ (i : Fin 6) : L (δ i) = δτ i :=
    periodicContinuousSumIncrements_initialRestriction hτ hτT u d i
  have hm₀ := hmargin tx₀
  have had := @periodicSumIncrements_eval_admissible T (hτ.trans hτT) s (inferInstance : Fact (4 ≤ s))
    (D T s) (inferInstance : NormedAddCommGroup (D T s)) (inferInstance : NormedSpace ℝ (D T s))
    K hK p a v ρ η m hm z hzn tx₀ hm₀.1 hm₀.2.1 hm₀.2.2.1 hm₀.2.2.2.1 hm₀.2.2.2.2
  have he (b : Z (hτ.trans hτT) s) (i : Fin 6) : ev (L b + δτ i) = ev₀ (b + δ i) := by
    have hh : L (b + δ i) = L b + δτ i :=
      (L.map_add b (δ i)).trans (congrArg (L b + ·) (hδ i))
    exact (congrArg ev hh.symm).trans
      (eval_periodicTimeAlgebraInitialRestrictionValue hτT (b + δ i) tx.1 tx.2)
  rw [he p 0, he a 1, he v 2, he η 4, he ρ 3]
  exact had

end DufetelleMath.MathematicalFinance
