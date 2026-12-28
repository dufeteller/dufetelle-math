/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicEnergyPivotTrace
import Foundations.Analysis.BochnerDualRepresentation
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The terminal adjoint in the first-jet periodic Bochner energy space. -/

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ENNReal

open LSV

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev L₂ (x y : ℝ) := PeriodicRectangleL2 x y
private abbrev JetHilbert (x y : ℝ) := WithLp 2 (L₂ x y × WithLp 2 (L₂ x y × L₂ x y))

private def firstJetHilbertEquiv (x y : ℝ) : (L₂ x y × L₂ x y × L₂ x y) ≃L[ℝ] JetHilbert x y :=
  ((ContinuousLinearEquiv.refl ℝ (L₂ x y)).prodCongr
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L₂ x y) (L₂ x y)).symm).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L₂ x y) (WithLp 2 (L₂ x y × L₂ x y))).symm

/-- The actual first Sobolev jets, equipped with the equivalent Hilbert sum norm. -/
def periodicFirstJetHilbert (x y : ℝ) : Submodule ℝ (JetHilbert x y) :=
  (periodicSobolevH1 x y).map (firstJetHilbertEquiv x y).toLinearEquiv.toLinearMap

/-- The chart keeps the original value and both weak derivative coordinates. -/
def periodicFirstJetHilbertEquiv (x y : ℝ) :
    periodicSobolevH1 x y ≃L[ℝ] periodicFirstJetHilbert x y :=
  (firstJetHilbertEquiv x y).submoduleMap _

theorem completeSpace_periodicFirstJetHilbert (x y : ℝ) : CompleteSpace (periodicFirstJetHilbert x y) := by
  let _ : CompleteSpace (periodicSobolevH1 x y) :=
    (Submodule.isClosed_topologicalClosure (R := ℝ) (M := L₂ x y × L₂ x y × L₂ x y) _).completeSpace_coe
  let e := (periodicFirstJetHilbertEquiv x y).symm
  exact (e.isUniformEmbedding.completeSpace_congr e.surjective).mpr inferInstance

private theorem norm_firstJetHilbertEquiv_apply (x y : ℝ) (z : L₂ x y × L₂ x y × L₂ x y) :
    ‖firstJetHilbertEquiv x y z‖ = √(‖z.1‖^2 + ‖z.2.1‖^2 + ‖z.2.2‖^2) := by
  change ‖(WithLp.toLp 2 (z.1, WithLp.toLp 2 z.2) : JetHilbert x y)‖ = _
  rw [WithLp.prod_norm_eq_of_L2]
  change √(‖z.1‖^2 + ‖(WithLp.toLp 2 z.2 : WithLp 2 (L₂ x y × L₂ x y))‖^2) = _
  rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity)]
  change √(‖z.1‖^2 + (‖z.2.1‖^2 + ‖z.2.2‖^2)) = _
  rw [add_assoc]

theorem norm_periodicFirstJetHilbertEquiv_le (x y : ℝ) :
    ‖(periodicFirstJetHilbertEquiv x y).toContinuousLinearMap‖ ≤ √3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  let z := u.val
  change ‖firstJetHilbertEquiv x y z‖ ≤ √3 * ‖z‖
  rw [norm_firstJetHilbertEquiv_apply, ← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  apply Real.sqrt_le_sqrt
  have h₁ : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have h₂ : ‖z.2.1‖ ≤ ‖z‖ := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : ‖z.2.2‖ ≤ ‖z‖ := (le_max_right _ _).trans (le_max_right _ _)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₁ (2 : ℕ),
    pow_le_pow_left₀ (norm_nonneg _) h₂ (2 : ℕ), pow_le_pow_left₀ (norm_nonneg _) h₃ (2 : ℕ)]

theorem norm_periodicFirstJetHilbertEquiv_symm_le (x y : ℝ) :
    ‖(periodicFirstJetHilbertEquiv x y).symm.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  let z := (firstJetHilbertEquiv x y).symm u.val
  change ‖z‖ ≤ ‖u.val‖
  have he : firstJetHilbertEquiv x y z = u.val := (firstJetHilbertEquiv x y).apply_symm_apply _
  rw [← he, norm_firstJetHilbertEquiv_apply]
  change max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖) ≤ _
  simp only [max_le_iff]
  have h (r : ℝ) (hr : 0 ≤ r) (hle : r^2 ≤ ‖z.1‖^2 + ‖z.2.1‖^2 + ‖z.2.2‖^2) :
      r ≤ √(‖z.1‖^2 + ‖z.2.1‖^2 + ‖z.2.2‖^2) :=
    (Real.sqrt_sq hr).symm.le.trans (Real.sqrt_le_sqrt hle)
  refine ⟨h _ (norm_nonneg _) ?_, h _ (norm_nonneg _) ?_, h _ (norm_nonneg _) ?_⟩ <;>
    linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2.1‖, sq_nonneg ‖z.2.2‖]

private abbrev I (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)
private abbrev X (x y T : ℝ) := ↥(periodicEnergyGraph x y T)
private abbrev V (x y : ℝ) := ↥(periodicSobolevH1 x y)
private abbrev H (x y : ℝ) := ↥(periodicFirstJetHilbert x y)
private abbrev Y (x y T : ℝ) := ↥(Lp (V x y →L[ℝ] ℝ) 2 (I T))

set_option maxHeartbeats 2900000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem norm_periodicFirstJetHilbertEquiv_distortion_le (x y : ℝ) :
    ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := H x y) (F := V x y)
      (periodicFirstJetHilbertEquiv x y).symm.toContinuousLinearMap *
    ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := V x y) (F := H x y)
      (periodicFirstJetHilbertEquiv x y).toContinuousLinearMap ≤ √3 := by
  let e : V x y ≃L[ℝ] H x y := periodicFirstJetHilbertEquiv x y
  have h := ContinuousLinearMap.opNorm_nonneg (𝕜 := ℝ) (𝕜₂ := ℝ) (E := V x y) (F := H x y)
    e.toContinuousLinearMap
  have hProd := mul_le_mul (norm_periodicFirstJetHilbertEquiv_symm_le x y)
    (norm_periodicFirstJetHilbertEquiv_le x y) h zero_le_one
  exact hProd.trans_eq (one_mul _)

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Exact terminal transposition gives a unique periodic energy adjoint
in Bochner L² of the original first Sobolev jets. -/
theorem existsUnique_periodicEnergyTerminalAdjoint {x y T : ℝ} (hx : 0 < x) (hy : 0 < y) (hT : 0 ≤ T)
    (L : X x y T →L[ℝ] Y x y T) (hL : L.IsInvertible) (Φ : L₂ x y →L[ℝ] ℝ) :
    let tr := periodicEnergyTerminalTrace hx hy hT
    ∃! u : Lp (V x y) 2 (I T),
      (∀ z : X x y T, (∫ t, (L z) t (u t) ∂I T) = Φ (tr z)) ∧
      ‖u‖ ≤ √3 * (‖Φ‖ *
        (ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := X x y T) (F := ↥(L₂ x y)) tr *
          ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Y x y T) (F := X x y T) L.inverse)) := by
  intro tr
  let _ : CompleteSpace (H x y) := completeSpace_periodicFirstJetHilbert x y
  let A := V x y
  let W := H x y
  let G := X x y T
  let E := ↥(L₂ x y)
  let e : A ≃L[ℝ] W := periodicFirstJetHilbertEquiv x y
  have h := @Analysis.existsUnique_terminalTraceTransposition_bochner A W
    (inferInstanceAs (NormedAddCommGroup A)) (inferInstanceAs (NormedSpace ℝ A))
    (inferInstanceAs (NormedAddCommGroup W)) (inferInstanceAs (InnerProductSpace ℝ W))
    (completeSpace_periodicFirstJetHilbert x y) ℝ inferInstance (I T) G E
    (inferInstanceAs (NormedAddCommGroup G)) (inferInstanceAs (NormedSpace ℝ G))
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
    e L hL tr Φ (Real.sqrt 3) (norm_periodicFirstJetHilbertEquiv_distortion_le x y)
  exact h

end
end DufetelleMath.MathematicalFinance
