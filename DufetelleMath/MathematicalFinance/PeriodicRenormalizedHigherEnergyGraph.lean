/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixScalarBound
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! The complete zero-trace parabolic graph in the sum norm of Section 5. -/

open MeasureTheory Set
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev H (n : ℕ) := periodicSobolevHn 1 1 n
private noncomputable abbrev Y (T : ℝ) (s : ℕ) := Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))
private noncomputable abbrev Yhigh (T : ℝ) (s : ℕ) := Lp (periodicSobolevHn 1 1 (s + 2)) 2 (volume.restrict (Ioc 0 T))
private noncomputable abbrev X (T : ℝ) (s : ℕ) := periodicHigherEnergyGraph 1 1 T s
private abbrev Z {T : ℝ} (hT : 0 ≤ T) (s : ℕ) := PeriodicSobolevTimeAlgebra hT s
private abbrev Pair {T : ℝ} (hT : 0 ≤ T) (s : ℕ) := WithLp 1 (Z hT s × Y T s)

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 130000

private theorem norm_state_coordinates_le (w : Z hT s) :
    ‖w.toGraph.val.1‖ + ‖w.toGraph.val.2‖ ≤ ‖w‖ := by
  have hC : (1 : ℝ) ≤ 4 * (2 : ℝ)^(s+2) :=
    (show (1 : ℝ) ≤ 4 * 1 by norm_num).trans
      (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by norm_num))
  rw [PeriodicSobolevTimeAlgebra.norm_eq]
  change _ ≤ (4 * (2 : ℝ)^(s+2)) * (‖w.toGraph.val.1‖ + ‖w.toGraph.val.2‖)
  exact le_mul_of_one_le_left (by positivity) hC

private noncomputable def stateValue : Z hT s →L[ℝ] Yhigh T s := by
  let L : Z hT s →ₗ[ℝ] Yhigh T s :=
    { toFun := fun z => z.toGraph.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Z hT s) (F := Yhigh T s) L 1 ?_
  intro w
  rw [one_mul]
  exact (le_add_of_nonneg_left (norm_nonneg w.toGraph.val.1)).trans (norm_state_coordinates_le hT s w)

private noncomputable def stateInitialTrace : Z hT s →L[ℝ] H (s + 1) := by
  let t₀ : ↥(Icc 0 T) := ⟨0,left_mem_Icc.mpr hT⟩
  let L : Z hT s →ₗ[ℝ] H (s + 1) :=
    { toFun := fun z => z.toGraph.val.1 t₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Z hT s) (F := H (s + 1)) L 1 ?_
  intro w
  rw [one_mul]
  exact (w.toGraph.val.1.norm_coe_le_norm t₀).trans
    ((le_add_of_nonneg_right (norm_nonneg w.toGraph.val.2)).trans (norm_state_coordinates_le hT s w))

private noncomputable def pairToOriginal : Pair hT s →L[ℝ] Yhigh T s × Y T s :=
  ((stateValue hT s).comp (WithLp.fstL 1 ℝ (Z hT s) (Y T s))).prod
    (WithLp.sndL 1 ℝ (Z hT s) (Y T s))

private noncomputable def pairTrace : Pair hT s →L[ℝ] H (s+1) :=
  (stateInitialTrace hT s).comp (WithLp.fstL 1 ℝ (Z hT s) (Y T s))

/-- The state and its weak time derivative, with the sum norm of Section 5 and zero trace. -/
noncomputable def periodicRenormalizedHigherEnergyGraph : Submodule ℝ (Pair hT s) :=
  (X T s).comap (pairToOriginal hT s).toLinearMap ⊓ (pairTrace hT s).ker

private theorem isClosed_periodicRenormalizedHigherEnergyGraph :
    IsClosed (periodicRenormalizedHigherEnergyGraph hT s : Set (Pair hT s)) := by
  have hX : IsClosed (X T s : Set (Yhigh T s × Y T s)) :=
    Analysis.isClosed_zeroTraceTimeGraph (periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)) 0
  exact (hX.preimage (pairToOriginal hT s).continuous).inter (pairTrace hT s).isClosed_ker

instance : CompleteSpace (periodicRenormalizedHigherEnergyGraph hT s) := by
  let _ : CompleteSpace (H s) := completeSpace_periodicSobolevHn 1 1 s
  exact (isClosed_periodicRenormalizedHigherEnergyGraph hT s).completeSpace_coe

/-- The state coordinate as it appears in the nonlinear source. -/
noncomputable def periodicRenormalizedState : periodicRenormalizedHigherEnergyGraph hT s →L[ℝ] Z hT s :=
  (WithLp.fstL 1 ℝ (Z hT s) (Y T s)).comp (periodicRenormalizedHigherEnergyGraph hT s).subtypeL

/-- The Bochner time derivative of the state. -/
noncomputable def periodicRenormalizedRate : periodicRenormalizedHigherEnergyGraph hT s →L[ℝ] Y T s :=
  (WithLp.sndL 1 ℝ (Z hT s) (Y T s)).comp (periodicRenormalizedHigherEnergyGraph hT s).subtypeL

/-- The state norm is exactly the renormalized norm of the field plus the source norm of its rate. -/
theorem periodicRenormalizedHigherEnergyGraph_norm_eq
    (u : periodicRenormalizedHigherEnergyGraph hT s) :
    ‖u‖ = ‖periodicRenormalizedState hT s u‖ + ‖periodicRenormalizedRate hT s u‖ :=
  WithLp.prod_norm_eq_of_L1 u.val

/-- The original Sobolev graph after forgetting the continuous representative. -/
noncomputable def periodicRenormalizedToOriginal :
    periodicRenormalizedHigherEnergyGraph hT s →L[ℝ] X T s :=
  ((pairToOriginal hT s).comp (periodicRenormalizedHigherEnergyGraph hT s).subtypeL).codRestrict
    (X T s) fun u => u.prop.1

/-- Each original trajectory supplies its representative in the renormalized state space. -/
noncomputable def periodicRenormalizedOfOriginal (u : X T s) : periodicRenormalizedHigherEnergyGraph hT s := by
  let z := periodicHigherGraphToTimeAlgebra hT s u
  refine ⟨WithLp.toLp 1 (z, u.val.2), ?_⟩
  change ((z.toGraph.val.2, u.val.2) ∈ X T s) ∧
    z.toGraph.val.1 ⟨0,left_mem_Icc.mpr hT⟩ = 0
  exact ⟨u.prop, (periodicHigherContinuousTrace_spec hT s u).1⟩

@[simp] theorem periodicRenormalizedToOriginal_ofOriginal (u : X T s) :
    periodicRenormalizedToOriginal hT s (periodicRenormalizedOfOriginal hT s u) = u := rfl

private theorem periodicRenormalizedToOriginal_injective :
    Function.Injective (periodicRenormalizedToOriginal hT s) := by
  intro u v huv
  have hval : u.val.fst.toGraph.val.2 = v.val.fst.toGraph.val.2 :=
    congrArg (fun x : X T s => x.val.1) huv
  have hRate : u.val.snd = v.val.snd := congrArg (fun x : X T s => x.val.2) huv
  have hz (x : periodicRenormalizedHigherEnergyGraph hT s) :
      x.val.fst.toGraph.val.1 ⟨0,left_mem_Icc.mpr hT⟩ = 0 :=
    LinearMap.mem_ker.mp x.prop.2
  have h₀ := (hz u).trans (hz v).symm
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1))
  have eu := (Analysis.mem_timeContinuousImageGraph_iff hT R _ _).mp u.val.fst.toGraph.prop
  have ev := (Analysis.mem_timeContinuousImageGraph_iff hT R _ _).mp v.val.fst.toGraph.prop
  have hrep := Analysis.eq_of_ae_eq_clamped_of_eq_initial hT _ _ h₀ (eu.trans (hval ▸ ev.symm))
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext (congrArg PeriodicSobolevTimeAlgebra.mk (Subtype.ext (Prod.ext hrep hval))) hRate

/-- The state graph equipped with the Section 5 norm has the same trajectories as the original
higher graph, with equivalent Banach norms. -/
noncomputable def periodicRenormalizedHigherEnergyGraphEquiv :
    periodicRenormalizedHigherEnergyGraph hT s ≃L[ℝ] X T s := by
  let _ : CompleteSpace (X T s) := completeSpace_periodicHigherEnergyGraph 1 1 T s
  exact ContinuousLinearEquiv.ofBijective (periodicRenormalizedToOriginal hT s)
    (LinearMap.ker_eq_bot.mpr (periodicRenormalizedToOriginal_injective hT s))
    (LinearMap.range_eq_top.mpr (fun u => ⟨periodicRenormalizedOfOriginal hT s u,
      periodicRenormalizedToOriginal_ofOriginal hT s u⟩))

/-- The state graph reconstructed from an original trajectory carries the Appendix A norm. -/
theorem periodicRenormalizedOfOriginal_norm (u : X T s) :
    ‖periodicRenormalizedOfOriginal hT s u‖ = periodicHigherRenormalizedGraphNorm hT s u :=
  periodicRenormalizedHigherEnergyGraph_norm_eq hT s _

/-- Transferring an invertible operator to the state space preserves its bound expressed in the
renormalized Appendix A norm. -/
theorem periodicRenormalizedInverse_bound (L : X T s →L[ℝ] Y T s) (hL : L.IsInvertible)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ f, periodicHigherRenormalizedGraphNorm hT s (L.inverse f) ≤ B * ‖f‖) :
    let Lr := L.comp (periodicRenormalizedHigherEnergyGraphEquiv hT s).toContinuousLinearMap
    Lr.IsInvertible ∧ ‖Lr.inverse‖ ≤ B := by
  intro Lr
  have hLr : Lr.IsInvertible := hL.comp ContinuousLinearMap.isInvertible_equiv
  refine ⟨hLr, ContinuousLinearMap.opNorm_le_bound _ hB ?_⟩
  intro f
  have he : Lr.inverse f = periodicRenormalizedOfOriginal hT s (L.inverse f) := by
    apply hLr.inverse_apply_eq.mpr
    change f = L (periodicRenormalizedToOriginal hT s (periodicRenormalizedOfOriginal hT s (L.inverse f)))
    exact (hL.self_apply_inverse f).symm.trans
      (congrArg L (periodicRenormalizedToOriginal_ofOriginal hT s (L.inverse f)).symm)
  calc
    _ = ‖periodicRenormalizedOfOriginal hT s (L.inverse f)‖ := congrArg norm he
    _ = periodicHigherRenormalizedGraphNorm hT s (L.inverse f) := periodicRenormalizedOfOriginal_norm hT s _
    _ ≤ _ := hb f

end DufetelleMath.MathematicalFinance
