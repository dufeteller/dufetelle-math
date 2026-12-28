/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicFourierGraphTruncation
import DufetelleMath.MathematicalFinance.PeriodicHilbertSource
import Foundations.Analysis.TimeMeshReconstruction

/-! A finite-dimensional Fourier and affine-time trial space in the zero-trace graph. -/

open MeasureTheory Set LSV

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private abbrev μ (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
private abbrev X (T : ℝ) (s : ℕ) := periodicHigherEnergyGraph 1 1 T s
private abbrev V (s N : ℕ) :=
  periodicSobolevFourierTrial (x := 1) (y := 1) zero_lt_one zero_lt_one (s+2) (periodicFrequencyBox N)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Integrating high Sobolev Fourier coefficients cell by cell gives a
conforming trajectory with zero initial trace. -/
def periodicConformingFourierTimeMap {T : ℝ} (hT : 0 ≤ T) (s N n : ℕ) :
    (Fin (n+1) → V s N) →ₗ[ℝ] X T s := by
  let _ : CompleteSpace (H (s+2)) := completeSpace_periodicSobolevHn 1 1 (s+2)
  let _ : CompleteSpace (H s) := completeSpace_periodicSobolevHn 1 1 s
  let K : (Fin (n+1) → V s N) →ₗ[ℝ] (Fin (n+1) → H (s+2)) :=
    LinearMap.pi fun j => (V s N).subtype.comp (LinearMap.proj j)
  let A := Analysis.timeMeshStepRate (E := ↥(H (s+2))) (μ := μ T) (Analysis.uniformTimeMesh hT n) (n+1)
  let J := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  exact (Analysis.zeroTraceGraphOfRate (μ := μ T) J 0).toLinearMap.comp (A.comp K)

/-- The selected Fourier modes and affine time pieces form a finite-dimensional
subspace of the original periodic parabolic graph. -/
def periodicConformingFourierTimeSpace {T : ℝ} (hT : 0 ≤ T) (s N n : ℕ) : Submodule ℝ (X T s) :=
  (periodicConformingFourierTimeMap hT s N n).range

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 180000 in
instance finiteDimensional_periodicConformingFourierTimeSpace {T : ℝ} (hT : 0 ≤ T) (s N n : ℕ) :
    FiniteDimensional ℝ (periodicConformingFourierTimeSpace hT s N n) := by
  let M := ↥(V s N)
  let A := Fin (n+1) → M
  let _ : FiniteDimensional ℝ M := finiteDimensional_periodicSobolevFourierTrial zero_lt_one zero_lt_one (s+2)
    (periodicFrequencyBox N)
  let _ : FiniteDimensional ℝ A := FiniteDimensional.finiteDimensional_pi' ℝ (fun _ : Fin (n+1) => M)
  let f : A →ₗ[ℝ] X T s := periodicConformingFourierTimeMap hT s N n
  change FiniteDimensional ℝ f.range
  exact Module.Finite.range f

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- A conforming coefficient array has a continuous representative whose
closed-cell pieces are affine and remain in the selected Fourier trial space. -/
theorem periodicConformingFourierTimeMap_value {T : ℝ} (hT : 0 ≤ T) (s N n : ℕ)
    (c : Fin (n+1) → V s N) :
    let a := Analysis.uniformTimeMesh hT n
    let w := periodicConformingFourierTimeMap hT s N n c
    ∃ u : ℝ → H (s+2), Continuous u ∧ u 0 = 0 ∧ u =ᵐ[μ T] w.val.1 ∧
      (∀ t ∈ Icc (0 : ℝ) T, u t ∈ V s N) ∧
      ∀ j : Fin (n+1), ∀ t ∈ Icc (a j) (a (j.val+1)),
        u t = u (a j) + (t-a j) • (c j).val := by
  intro a w
  let _ : CompleteSpace (H (s+2)) := completeSpace_periodicSobolevHn 1 1 (s+2)
  let s₀ : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT⟩
  let sT : Icc (0 : ℝ) T := ⟨T, right_mem_Icc.mpr hT⟩
  have hst : s₀ ≤ sT := hT
  have ha0 : a 0 = 0 := congrArg Subtype.val (uniformIntervalSubdivision_zero s₀ sT hst n)
  have haT : a (n+1) = T := congrArg Subtype.val (uniformIntervalSubdivision_end s₀ sT hst n)
  have ha : Monotone a := uniformIntervalSubdivision_monotone s₀ sT hst n
  have hμ : (volume : Measure ℝ).restrict (Ioc (a 0) (a (n+1))) = μ T := by rw [ha0, haT]
  let d (j : Fin (n+1)) : H (s+2) := (c j).val
  let q := Analysis.timeMeshStepRate (μ := μ T) a (n+1) d
  let u (t : ℝ) := ∫ r in a 0..t, q r ∂μ T
  obtain ⟨hu, hu0, he, haf⟩ := Analysis.timeMeshStepPrimitive_spec_of_measure ha d hμ.symm
  change u (a 0) = 0 at hu0
  rw [ha0] at hu0
  refine ⟨u, hu, hu0, ?_, ?_, haf⟩
  · have hrep : Analysis.timePrimitiveLp (a 0) q = w.val.1 :=
      congrArg (fun l => Analysis.timePrimitiveLp l q) ha0
    exact he.symm.trans (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp (H (s+2)) 2 (μ T) =>
      (f : ℝ → H (s+2))) hrep))
  · have hnode : ∀ j ≤ n+1, u (a j) ∈ V s N := by
      intro j hj
      induction j with
      | zero => rw [ha0, hu0]; exact (V s N).zero_mem
      | succ j ih =>
        have hj' : j < n+1 := hj
        let i : Fin (n+1) := ⟨j, hj'⟩
        have hA := haf i (a (j+1)) ⟨ha (Nat.le_succ _), le_rfl⟩
        change u (a (j+1)) = u (a j) + (a (j+1)-a j) • (c i).val at hA
        rw [hA]
        exact (V s N).add_mem (ih (Nat.le_of_succ_le hj)) ((V s N).smul_mem _ (c i).prop)
    intro t ht
    rcases ht.1.eq_or_lt with hz | hz
    · rw [← hz, hu0]
      exact (V s N).zero_mem
    · have ht' : t ∈ Ioc (a 0) (a (n+1)) := by rw [ha0, haT]; exact ⟨hz, ht.2⟩
      obtain ⟨j, hj, hc⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc (n+1) a ht')
      let i : Fin (n+1) := ⟨j, Finset.mem_range.mp hj⟩
      have hA := haf i t (Ioc_subset_Icc_self hc)
      change u t = u (a j) + (t-a j) • (c i).val at hA
      rw [hA]
      exact (V s N).add_mem (hnode j i.isLt.le) ((V s N).smul_mem _ (c i).prop)

private abbrev Y (T : ℝ) (s : ℕ) := ↥(Lp (H s) 2 (μ T))

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Exact Hilbert least squares on the Fourier and affine-time trial space,
with the continuous inverse constant in the residual error bound. -/
theorem existsUnique_periodicFourierTime_leastSquares {T : ℝ} (hT : 0 ≤ T) (s N n : ℕ)
    (L : X T s →L[ℝ] Y T s) (hL : L.IsInvertible) {B : ℝ}
    (hB : ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Y T s) (F := ↥(X T s)) L.inverse ≤ B)
    (f : Y T s) :
    let W := periodicConformingFourierTimeSpace hT s N n
    let E := periodicHilbertSourceEquiv 1 1 T s
    let A := E.toContinuousLinearMap.comp L
    ∃! w : X T s, w ∈ W ∧
      (∀ v ∈ W, ‖E (L w - f)‖ ≤ ‖E (L v - f)‖) ∧
      ‖L.inverse f - w‖ ≤ B * ‖E (f - L w)‖ ∧
      ∀ v ∈ W, B * ‖E (f - L w)‖ ≤
        B * ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := ↥(X T s))
          (F := PeriodicHilbertSource 1 1 T s) A * ‖L.inverse f - v‖ := by
  intro W E A
  let _ : FiniteDimensional ℝ W := finiteDimensional_periodicConformingFourierTimeSpace hT s N n
  exact @existsUnique_periodic_conforming_leastSquares (↥(X T s))
    (inferInstanceAs (NormedAddCommGroup ↥(X T s))) (inferInstanceAs (NormedSpace ℝ ↥(X T s)))
    1 1 T s L hL W inferInstance B hB f

end
end DufetelleMath.MathematicalFinance
