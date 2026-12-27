/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentHigherPhysicalTimePath
import DufetelleMath.MathematicalFinance.PeriodicHigherEnergyUniformEstimate
import DufetelleMath.MathematicalFinance.TangentTimeContinuation

/-! Uniform strong regularity estimates for the physical parabolic family. -/

open MeasureTheory Set LSV

namespace DufetelleMath.MathematicalFinance

noncomputable section

local notation "H" => periodicSobolevHn 1 1
private abbrev E := periodicSobolevH1 1 1
private abbrev F := periodicSobolevHminusOne 1 1
private abbrev Smooth := smoothPeriodicFunctions 1 1
private abbrev Cell := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

local instance physicalRegularityDualNorm : NormedAddCommGroup F := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
local instance physicalRegularityDualSpace : NormedSpace ℝ F := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))

local instance physicalRegularityFormNorm (s : ℕ) : NormedAddCommGroup (H (s + 2) →L[ℝ] H s) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H (s + 2)) (H s) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

local instance energyRegularityFormNorm : NormedAddCommGroup (E →L[ℝ] F) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ E F inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    [LocallyCompactSpace P] {T : ℝ}

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2100000 in
/-- The physical generators at adjacent strong orders agree after
restricting the value and source jets. -/
theorem tangentHigherPhysicalSpatialOperator_restrict_succ (s : ℕ) (d : TorusLSVData)
    (hx : d.Lx = 1) (hy : d.Ly = 1) (u : H (s + 3)) :
    periodicSobolevHnRestrict 1 1 (Nat.le_succ s) (tangentHigherPhysicalSpatialOperator (s + 1) d hx hy u) =
      tangentHigherPhysicalSpatialOperator s d hx hy (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2)) u) := by
  let M := tangentHigherPhysicalMultipliers (s + 3) d hx hy
  let N := tangentHigherPhysicalMultipliers (s + 2) d hx hy
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2))
  let r := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1))
  let Q := periodicSobolevHnRestrict 1 1 (Nat.le_succ s)
  let U := periodicTangentCurrentsFromMultipliers (s + 2) M u
  let V := periodicTangentCurrentsFromMultipliers (s + 1) N (R u)
  have e : (r U.1, r U.2) = V :=
    periodicTangentCurrentsFromMultipliers_restrict (s + 1) M N
      (tangentHigherPhysicalMultipliers_comp_restrict (Nat.le_succ (s + 2)) d hx hy) u
  have hxD (v : H (s + 2)) : Q (periodicSobolevHnDx 1 1 (s + 1) v) = periodicSobolevHnDx 1 1 s (r v) :=
    DFunLike.congr_fun (periodicSobolevHnDx_comp_restrict 1 1 (Nat.le_succ s)).symm v
  have hyD (v : H (s + 2)) : Q (periodicSobolevHnDy 1 1 (s + 1) v) = periodicSobolevHnDy 1 1 s (r v) :=
    DFunLike.congr_fun (periodicSobolevHnDy_comp_restrict 1 1 (Nat.le_succ s)).symm v
  have ex : r U.1 = V.1 := congrArg Prod.fst e
  have ey : r U.2 = V.2 := congrArg Prod.snd e
  change Q (-(periodicSobolevHnDx 1 1 (s + 1) U.1 + periodicSobolevHnDy 1 1 (s + 1) U.2)) =
    -(periodicSobolevHnDx 1 1 s V.1 + periodicSobolevHnDy 1 1 s V.2)
  rw [map_neg, map_add, hxD, hyD, ex, ey]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 6800000 in
private theorem exists_uniform_tangentHigherPhysicalParabolic_zero_bound (hT : 0 ≤ T)
    (d : P × ↥(Icc 0 T) → TorusLSVData) (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity 2 d)
    (hc : Continuous (fun w : (P × ↥(Icc 0 T)) × Cell => tangentCurrentCoefficientVector (d w.1) w.2.val))
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hlower : ∀ p (u : periodicEnergyGraph 1 1 T), ‖u‖ ≤ K₀ * ‖tangentParabolicFamily d hc hT p u‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p (u : periodicHigherEnergyGraph 1 1 T 0),
      ‖u‖ ≤ K * ‖tangentHigherPhysicalParabolicOperator hT 0 d hx hy hd p u‖ := by
  let A := tangentHigherPhysicalTimePath hT 0 d hx hy hd
  let B := tangentSpatialTimePath d hc hT
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let W (p : P) (t : ℝ) := (p, Analysis.clampTimeInterval hT t)
  have eA (p : P) (t : ℝ) : A p t = tangentHigherPhysicalSpatialOperator 0 (d (W p t)) (hx (W p t)) (hy (W p t)) :=
    tangentHigherPhysicalTimePath_apply hT 0 d hx hy hd p t
  have hB (p : P) (t : ℝ) (u v : Smooth) :
      B p t (smoothPeriodicSobolevLinearJet 1 1 u) (smoothPeriodicSobolevLinearJet 1 1 v) =
        -(∫ z, v.val z * (partialX (tangentPriceCurrent (d (W p t)) u.val) z +
          partialY (tangentFactorCurrent (d (W p t)) u.val) z) ∂rectangleMeasure 1 1) :=
    tangentSpatialTimePath_on_smooth_clamped d hc hT hx hy p t u.val v.val u.prop.1 v.prop.1 u.prop.2 v.prop.2
  have compat (p : P) : ∀ᵐ t ∂μ, ∀ v : H 2, periodicSobolevHnToHminusOne 1 1 0 (A p t v) =
      B p t (periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide) v) := ae_of_all _ fun t v => by
    have he := DFunLike.congr_fun (eA p t) v
    rw [he]
    exact DFunLike.congr_fun
      (tangentHigherSpatialOperator_compatible_with_energy 0 (d (W p t))
        (tangentHigherPhysicalSpatialOperator 0 (d (W p t)) (hx (W p t)) (hy (W p t))) (B p t)
        (tangentHigherPhysicalSpatialOperator_on_smooth 0 (d (W p t)) (hx (W p t)) (hy (W p t))) (hB p t)) v
  obtain ⟨C,hC,hcomm⟩ := exists_uniform_tangentHigherPhysicalWeakSpatialCommutator_bound d hx hy hd
  have h (p : P) (i : Fin 2) : ∀ᵐ t ∂μ, ∀ v : H 2,
      ‖B p t (periodicSobolevH2EnergyDerivative i v) - periodicSobolevH0WeakDerivative i (A p t v)‖ ≤
        C i * ‖periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide) v‖ := ae_of_all _ fun t v => by
    have he := DFunLike.congr_fun (eA p t) v
    rw [he]
    exact hcomm (W p t) i (B p t) (hB p t) v
  have cA : Continuous A := continuous_tangentHigherPhysicalTimePath hT 0 d hx hy hd
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn (f := A) cA.continuousOn
  have hb (p : P) (u : periodicEnergyGraph 1 1 T) :
      ‖u‖ ≤ K₀ * ‖periodicWeakTimeOperatorPath 1 1 T (B p) u‖ := hlower p u
  exact @exists_uniform_periodicHigherEnergyGraph_zero_bound P T A B compat C hC h K₀ L hK₀
    (fun p => hL p (mem_univ p)) hb

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 6800000 in
private theorem exists_uniform_tangentHigherPhysicalParabolic_succ_bound (hT : 0 ≤ T) (s : ℕ)
    (d : P × ↥(Icc 0 T) → TorusLSVData) (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 3) d) {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hlower : ∀ p (u : periodicHigherEnergyGraph 1 1 T s),
      ‖u‖ ≤ K₀ * ‖tangentHigherPhysicalParabolicOperator hT s d hx hy (hd.restrict (Nat.le_succ _)) p u‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p (u : periodicHigherEnergyGraph 1 1 T (s + 1)),
      ‖u‖ ≤ K * ‖tangentHigherPhysicalParabolicOperator hT (s + 1) d hx hy hd p u‖ := by
  let A := tangentHigherPhysicalTimePath hT (s + 1) d hx hy hd
  let B := tangentHigherPhysicalTimePath hT s d hx hy (hd.restrict (Nat.le_succ _))
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2))
  let Q := periodicSobolevHnRestrict 1 1 (Nat.le_succ s)
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let W (p : P) (t : ℝ) := (p, Analysis.clampTimeInterval hT t)
  have eA (p : P) (t : ℝ) : A p t = tangentHigherPhysicalSpatialOperator (s + 1) (d (W p t)) (hx (W p t)) (hy (W p t)) :=
    tangentHigherPhysicalTimePath_apply hT (s + 1) d hx hy hd p t
  have eB (p : P) (t : ℝ) : B p t = tangentHigherPhysicalSpatialOperator s (d (W p t)) (hx (W p t)) (hy (W p t)) :=
    tangentHigherPhysicalTimePath_apply hT s d hx hy (hd.restrict (Nat.le_succ _)) p t
  have h₀ (p : P) : ∀ᵐ t ∂μ, ∀ v : H (s + 3), Q (A p t v) = B p t (R v) := ae_of_all _ fun t v => by
    have ea := DFunLike.congr_fun (eA p t) v
    have eb := DFunLike.congr_fun (eB p t) (R v)
    rw [ea, eb]
    exact tangentHigherPhysicalSpatialOperator_restrict_succ s (d (W p t)) (hx (W p t)) (hy (W p t)) v
  obtain ⟨C,hC,hcomm⟩ := exists_uniform_tangentHigherPhysicalSpatialCommutator_bound s d hx hy hd
  have h (p : P) (i : Fin 2) : ∀ᵐ t ∂μ, ∀ v : H (s + 3),
      let D := if i = 0 then periodicSobolevHnDx 1 1 else periodicSobolevHnDy 1 1
      ‖B p t (D (s + 2) v) - D s (A p t v)‖ ≤ C i * ‖R v‖ := ae_of_all _ fun t v => by
    let D := if i = 0 then periodicSobolevHnDx 1 1 else periodicSobolevHnDy 1 1
    change ‖B p t (D (s + 2) v) - D s (A p t v)‖ ≤ C i * ‖R v‖
    have ea := DFunLike.congr_fun (eA p t) v
    have eb := DFunLike.congr_fun (eB p t) (D (s + 2) v)
    rw [norm_sub_rev, ea, eb]
    exact hcomm (W p t) i v
  have cA : Continuous A := continuous_tangentHigherPhysicalTimePath hT (s + 1) d hx hy hd
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn (f := A) cA.continuousOn
  have hb (p : P) (u : periodicHigherEnergyGraph 1 1 T s) :
      ‖u‖ ≤ K₀ * ‖periodicHigherTimeOperatorPath 1 1 T s (B p) u‖ := hlower p u
  exact @exists_uniform_periodicHigherEnergyGraph_succ_bound P T s A B h₀ C hC h K₀ L hK₀
    (fun p => hL p (mem_univ p)) hb

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 2400000 in
/-- An energy estimate uniform on a compact physical family propagates
to every integer-order strong parabolic graph, under joint continuity of
the primitive spatial jets through that graph's input order. -/
theorem exists_uniform_tangentHigherPhysicalParabolic_bound (hT : 0 ≤ T) (s : ℕ)
    (d : P × ↥(Icc 0 T) → TorusLSVData) (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d)
    (hc : Continuous (fun w : (P × ↥(Icc 0 T)) × Cell => tangentCurrentCoefficientVector (d w.1) w.2.val))
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hlower : ∀ p (u : periodicEnergyGraph 1 1 T), ‖u‖ ≤ K₀ * ‖tangentParabolicFamily d hc hT p u‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p (u : periodicHigherEnergyGraph 1 1 T s),
      ‖u‖ ≤ K * ‖tangentHigherPhysicalParabolicOperator hT s d hx hy hd p u‖ := by
  induction s with
  | zero => exact exists_uniform_tangentHigherPhysicalParabolic_zero_bound hT d hx hy hd hc hK₀ hlower
  | succ s ih =>
    obtain ⟨K,hK,hlow⟩ := ih (hd.restrict (Nat.le_succ (s + 2)))
    exact exists_uniform_tangentHigherPhysicalParabolic_succ_bound hT s d hx hy hd hK hlow

end
end DufetelleMath.MathematicalFinance
