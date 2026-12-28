/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra
import DufetelleMath.MathematicalFinance.PeriodicHigherFibreProjection
import Mathlib.Tactic.FinCases

/-! Bounded operators used in the periodic nonlinear source of Section 5. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev H (k : ℕ) := periodicSobolevHn 1 1 k
private noncomputable abbrev μ (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)
private abbrev Time (T : ℝ) := ↥(Icc 0 T)

set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Fibre averaging operates on both coordinates of the time
intersection and preserves the almost-everywhere restriction relation. -/
noncomputable def periodicSobolevTimeZFibreProjection {T : ℝ} (hT : 0 ≤ T) (s : ℕ) :
    periodicSobolevTimeZ hT s →L[ℝ] periodicSobolevTimeZ hT s := by
  let R : H (s+2) →L[ℝ] H (s+1) := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  let P := periodicHigherFibreProjection (s+2)
  let Q := periodicHigherFibreProjection (s+1)
  let X := C(Time T, H (s+1))
  let Y := Lp (H (s+2)) 2 (μ T)
  let Qc : X →L[ℝ] X := Q.compLeftContinuous ℝ (Time T)
  let Pp : Y →L[ℝ] Y := P.compLpL 2 (μ T)
  let M := (Qc.comp (ContinuousLinearMap.fst ℝ X Y)).prod (Pp.comp (ContinuousLinearMap.snd ℝ X Y))
  refine (M.comp (periodicSobolevTimeZ hT s).subtypeL).codRestrict _ fun w => ?_
  change (Qc w.val.1, Pp w.val.2) ∈ Analysis.timeContinuousImageGraph hT R
  apply (Analysis.mem_timeContinuousImageGraph_iff hT R _ _).mpr
  have hw := (Analysis.mem_timeContinuousImageGraph_iff hT R w.val.1 w.val.2).mp w.prop
  have hp := P.coeFn_compLpL w.val.2
  filter_upwards [hw, hp] with t ht htP
  change Q (w.val.1 (Analysis.clampTimeInterval hT t)) = R ((Pp w.val.2) t)
  rw [ht, htP]
  exact DFunLike.congr_fun (periodicHigherFibreProjection_commutes_restrict (Nat.le_succ (s+1))).symm _

set_option maxHeartbeats 2300000 in
/-- Fibre averaging is a contraction for the sum norm of the
intersection used in Section 5. -/
theorem periodicSobolevTimeZFibreProjection_sum_norm_le {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (w : periodicSobolevTimeZ hT s) :
    periodicSobolevTimeZSumNorm (periodicSobolevTimeZFibreProjection hT s w) ≤
      periodicSobolevTimeZSumNorm w := by
  let P := periodicHigherFibreProjection (s+2)
  let Q := periodicHigherFibreProjection (s+1)
  let tr := w.val.1
  let qc : C(Time T, H (s+1)) := Q.compLeftContinuous ℝ (Time T) tr
  let vp := P.compLpL 2 (μ T) w.val.2
  have hC : ‖qc‖ ≤ ‖tr‖ := by
    have hn : 0 ≤ ‖tr‖ := (norm_nonneg _).trans (ContinuousMap.norm_coe_le_norm tr ⟨0,left_mem_Icc.mpr hT⟩)
    refine (ContinuousMap.norm_le qc hn).mpr fun t => ?_
    have hQ : ‖Q (tr t)‖ ≤ ‖tr t‖ :=
      (Q.le_opNorm _).trans ((mul_le_mul_of_nonneg_right (norm_periodicHigherFibreProjection_le_one _) (norm_nonneg _)).trans_eq (one_mul _))
    exact hQ.trans (ContinuousMap.norm_coe_le_norm tr t)
  have hV : ‖vp‖ ≤ ‖w.val.2‖ :=
    (P.norm_compLp_le w.val.2).trans ((mul_le_mul_of_nonneg_right
      (norm_periodicHigherFibreProjection_le_one _) (norm_nonneg _)).trans_eq (one_mul _))
  change ‖qc‖ + ‖vp‖ ≤ ‖tr‖ + ‖w.val.2‖
  exact add_le_add hC hV

set_option maxHeartbeats 1500000 in
/-- The factor average followed by lifting is contractive also in the
renormalized real time-algebra norm. -/
theorem PeriodicSobolevTimeAlgebra.norm_fibreProjection_le {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (w : PeriodicSobolevTimeAlgebra hT s) :
    ‖(⟨periodicSobolevTimeZFibreProjection hT s w.toGraph⟩ : PeriodicSobolevTimeAlgebra hT s)‖ ≤ ‖w‖ := by
  let C := (4 : ℝ) * (2 : ℝ)^(s+2)
  let v := periodicSobolevTimeZFibreProjection hT s w.toGraph
  change C * periodicSobolevTimeZSumNorm v ≤ C * periodicSobolevTimeZSumNorm w.toGraph
  have hn : 0 ≤ C := by dsimp only [C]; positivity
  exact mul_le_mul_of_nonneg_left (periodicSobolevTimeZFibreProjection_sum_norm_le hT s w.toGraph) hn

/-- The four spatial operators used in the Section 5 expression for
the nonlinear source. They are the price operator, the mixed derivative,
half the second factor derivative and the first factor derivative. -/
noncomputable def periodicSobolevTimeSourceOperators (s : ℕ) : Fin 4 → H (s+2) →L[ℝ] H s :=
  let DX := periodicSobolevHnDx 1 1 (s+1)
  let DY := periodicSobolevHnDy 1 1 (s+1)
  let Dx := periodicSobolevHnDx 1 1 s
  let Dy := periodicSobolevHnDy 1 1 s
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ s)
  ![(1/2 : ℝ) • (Dx.comp DX + R.comp DX), Dx.comp DY, (1/2 : ℝ) • Dy.comp DY, R.comp DY]

set_option maxHeartbeats 2600000 in
/-- Each of the four spatial operators has norm at most one from
order `s+2` to order `s` in the maximum jet norms. -/
theorem norm_periodicSobolevTimeSourceOperators_le_one (s : ℕ) (i : Fin 4) :
    ‖periodicSobolevTimeSourceOperators s i‖ ≤ 1 := by
  let DX := periodicSobolevHnDx 1 1 (s+1)
  let DY := periodicSobolevHnDy 1 1 (s+1)
  let Dx := periodicSobolevHnDx 1 1 s
  let Dy := periodicSobolevHnDy 1 1 s
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ s)
  refine (periodicSobolevTimeSourceOperators s i).opNorm_le_bound zero_le_one fun u => ?_
  have hDX : ‖DX u‖ ≤ ‖u‖ := norm_periodicSobolevHnDx_apply_le 1 1 (s+1) u
  have hDY : ‖DY u‖ ≤ ‖u‖ := norm_periodicSobolevHnDy_apply_le 1 1 (s+1) u
  have hR (v : H (s+1)) : ‖R v‖ ≤ ‖v‖ := norm_periodicSobolevHnRestrict_apply_le 1 1 (Nat.le_succ s) v
  have hx (v : H (s+1)) : ‖Dx v‖ ≤ ‖v‖ := norm_periodicSobolevHnDx_apply_le 1 1 s v
  have hy (v : H (s+1)) : ‖Dy v‖ ≤ ‖v‖ := norm_periodicSobolevHnDy_apply_le 1 1 s v
  rw [one_mul]
  fin_cases i
  · change ‖(1/2 : ℝ) • (Dx (DX u) + R (DX u))‖ ≤ ‖u‖
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    have hb := (norm_add_le (Dx (DX u)) (R (DX u))).trans (add_le_add (hx _) (hR _))
    linarith only [hb,hDX]
  · exact (hx (DY u)).trans hDY
  · change ‖(1/2 : ℝ) • Dy (DY u)‖ ≤ ‖u‖
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    have hb := (hy (DY u)).trans hDY
    linarith only [hb,norm_nonneg (Dy (DY u))]
  · exact (hR (DY u)).trans hDY

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Apply a spatial map to the strong Bochner coordinate of the time
intersection. -/
noncomputable def periodicSobolevTimeZSpatialMap {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (D : H (s+2) →L[ℝ] H s) :
    periodicSobolevTimeZ hT s →L[ℝ] Lp (H s) 2 (μ T) := by
  let G := Lp (H (s+2)) 2 (μ T)
  let Y := Lp (H s) 2 (μ T)
  let C := C(Time T, H (s+1))
  let I : periodicSobolevTimeZ hT s →L[ℝ] C × G := (periodicSobolevTimeZ hT s).subtypeL
  let S : C × G →L[ℝ] G := ContinuousLinearMap.snd ℝ C G
  let Dp : G →L[ℝ] Y := D.compLpL 2 (μ T)
  exact Dp.comp (S.comp I)

set_option maxHeartbeats 2300000 in
/-- Each of the four spatial operators used in the nonlinear source
has norm at most one from the renormalized real time algebra to the
Bochner source space. -/
theorem norm_periodicSobolevTimeSourceOperator_apply_le {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (i : Fin 4) (w : PeriodicSobolevTimeAlgebra hT s) :
      ‖periodicSobolevTimeZSpatialMap hT s (periodicSobolevTimeSourceOperators s i) w.toGraph‖ ≤ ‖w‖ := by
  let D := periodicSobolevTimeSourceOperators s i
  let v := w.toGraph.val.2
  let C := (4 : ℝ) * (2 : ℝ)^(s+2)
  have hc : 1 ≤ C := (show (1 : ℝ) ≤ 4 * 1 by norm_num).trans
    (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by norm_num))
  have hD : ‖D‖ ≤ 1 := norm_periodicSobolevTimeSourceOperators_le_one s i
  have hv : ‖v‖ ≤ periodicSobolevTimeZSumNorm w.toGraph := by
    let tr : C(Time T, H (s+1)) := w.toGraph.val.1
    have htr : 0 ≤ ‖tr‖ := (norm_nonneg _).trans (ContinuousMap.norm_coe_le_norm tr ⟨0,left_mem_Icc.mpr hT⟩)
    exact le_add_of_nonneg_left htr
  have hZ : 0 ≤ periodicSobolevTimeZSumNorm w.toGraph := (norm_nonneg v).trans hv
  calc
    ‖D.compLpL 2 (μ T) v‖ ≤ ‖D‖ * ‖v‖ := D.norm_compLp_le _
    _ ≤ ‖v‖ := (mul_le_mul_of_nonneg_right hD (norm_nonneg v)).trans_eq (one_mul _)
    _ ≤ periodicSobolevTimeZSumNorm w.toGraph := hv
    _ ≤ C * periodicSobolevTimeZSumNorm w.toGraph :=
      (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hc hZ)
    _ = ‖w‖ := (PeriodicSobolevTimeAlgebra.norm_eq w).symm

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ}

private abbrev W (hT : 0 ≤ T) (s : ℕ) := PeriodicSobolevTimeAlgebra hT s

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The lifted fibre average as a continuous linear map on the renormalized algebra. -/
noncomputable def periodicTimeAlgebraFibreProjection : W hT s →L[ℝ] W hT s := by
  let P := periodicSobolevTimeZFibreProjection hT s
  let F : W hT s →ₗ[ℝ] W hT s :=
    { toFun := fun w => ⟨P w.toGraph⟩
      map_add' := fun u v => congrArg (fun w : periodicSobolevTimeZ hT s => (⟨w⟩ : W hT s))
        (map_add P u.toGraph v.toGraph)
      map_smul' := fun c u => congrArg (fun w : periodicSobolevTimeZ hT s => (⟨w⟩ : W hT s))
        (map_smul P c u.toGraph) }
  exact F.mkContinuous 1 fun x => (PeriodicSobolevTimeAlgebra.norm_fibreProjection_le hT s x).trans_eq (one_mul _).symm

set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The four Bochner source maps on the renormalized algebra. -/
noncomputable def periodicTimeAlgebraSourceOperator (i : Fin 4) :
    W hT s →L[ℝ] Lp (H s) 2 (μ T) := by
  let D := periodicSobolevTimeZSpatialMap hT s (periodicSobolevTimeSourceOperators s i)
  let F : W hT s →ₗ[ℝ] Lp (H s) 2 (μ T) :=
    { toFun := fun q => D q.toGraph
      map_add' := fun u v => map_add D u.toGraph v.toGraph
      map_smul' := fun c u => map_smul D c u.toGraph }
  exact F.mkContinuous 1 fun w =>
    (norm_periodicSobolevTimeSourceOperator_apply_le hT s i w).trans_eq (one_mul _).symm

theorem norm_periodicTimeAlgebraFibreProjection_le :
    ‖(periodicTimeAlgebraFibreProjection : W hT s →L[ℝ] W hT s)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w =>
    (PeriodicSobolevTimeAlgebra.norm_fibreProjection_le hT s w).trans_eq (one_mul _).symm

theorem norm_periodicTimeAlgebraSourceOperator_le (i : Fin 4) :
    ‖periodicTimeAlgebraSourceOperator (hT := hT) (s := s) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w =>
    (norm_periodicSobolevTimeSourceOperator_apply_le hT s i w).trans_eq (one_mul _).symm

end DufetelleMath.MathematicalFinance
