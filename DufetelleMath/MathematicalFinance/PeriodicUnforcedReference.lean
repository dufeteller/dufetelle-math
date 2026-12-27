/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicInitialGraphRestriction
import Foundations.Analysis.ShortTimeSource
import DufetelleMath.MathematicalFinance.PeriodicRecalibrationBranch
import Foundations.Analysis.AffineTimePrimitive

/-! Passage from the centered residual to the equation with fixed initial data. -/

open MeasureTheory Set intervalIntegral

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private noncomputable abbrev μ (T : ℝ) := volume.restrict (Ioc 0 T)
private noncomputable abbrev Y (T : ℝ) (s : ℕ) := Lp (H s) 2 (μ T)

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

set_option maxHeartbeats 5500000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Adding a state with zero initial trace preserves the initial value
in the affine Bochner primitive relation. -/
theorem periodicAffinePrimitive_add_state
    (p : PeriodicSobolevTimeAlgebra hT s) (p₀ : H s) (pRate : Y T s)
    (u : periodicRenormalizedHigherEnergyGraph hT s)
    (hp : ∀ᵐ t ∂μ T,
      periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2) (p.toGraph.val.2 t) =
        p₀ + ∫ r in 0..t, pRate r ∂μ T) :
    let w := p + periodicRenormalizedState hT s u
    let v := pRate + periodicRenormalizedRate hT s u
    (∀ᵐ t ∂μ T,
      periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2) (w.toGraph.val.2 t) =
        p₀ + ∫ r in 0..t, v r ∂μ T) ∧
      w.toGraph.val.1 ⟨0,left_mem_Icc.mpr hT⟩ = p.toGraph.val.1 ⟨0,left_mem_Icc.mpr hT⟩ := by
  intro w v
  let _ : CompleteSpace (H s) := completeSpace_periodicSobolevHn 1 1 s
  let J := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  let U := periodicRenormalizedToOriginal hT s u
  constructor
  · let hv := Analysis.affinePrimitive_add_zeroTrace J 0 p.toGraph.val.2 p₀ pRate U hp
    exact hv
  · change p.toGraph.val.1 ⟨0,left_mem_Icc.mpr hT⟩ +
      (periodicRenormalizedState hT s u).toGraph.val.1 ⟨0,left_mem_Icc.mpr hT⟩ = _
    rw [show (periodicRenormalizedState hT s u).toGraph.val.1 ⟨0,left_mem_Icc.mpr hT⟩ = 0 from u.prop.2,
      add_zero]

set_option maxHeartbeats 5600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- At a zero of the centered recalibration residual, adding the
perturbation to an exact reference solves the physical equation with
the reference's initial value. -/
theorem periodicRecalibration_unforcedPrimitive
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (K : D →L[ℝ] Fin 5 → PeriodicSobolevTimeAlgebra hT s)
    (a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s) (p₀ : H s)
    (u : periodicRenormalizedHigherEnergyGraph hT s) (d : D)
    (href : ∀ᵐ t ∂μ T,
      periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2) (p.toGraph.val.2 t) = p₀ +
        ∫ r in 0..t, periodicSourceOnSumIncrements K a v p ρ η b sqrtc 0 r ∂μ T)
    (hzero : Analysis.centeredSourceResidual (periodicRenormalizedRate hT s)
      (periodicSourceOnSumIncrements K a v p ρ η b sqrtc) u d = 0) :
    let w := p + periodicRenormalizedState hT s u
    let v := periodicSourceOnSumIncrements K a v p ρ η b sqrtc (WithLp.toLp 1 (u,d))
    (∀ᵐ t ∂μ T,
      periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2) (w.toGraph.val.2 t) =
        p₀ + ∫ r in 0..t, v r ∂μ T) ∧
      w.toGraph.val.1 ⟨0,left_mem_Icc.mpr hT⟩ = p.toGraph.val.1 ⟨0,left_mem_Icc.mpr hT⟩ := by
  intro w rhs
  let N := periodicSourceOnSumIncrements K a v p ρ η b sqrtc
  let rate := periodicRenormalizedRate hT s
  have h : rate u + N 0 - rhs = 0 := hzero
  have he : N 0 + rate u = rhs := (add_comm _ _).trans (sub_eq_zero.mp h)
  have result := periodicAffinePrimitive_add_state p p₀ (N 0) u href
  change (∀ᵐ t ∂μ T, periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2) (w.toGraph.val.2 t) =
    p₀ + ∫ r in 0..t, (N 0 + rate u) r ∂μ T) ∧ _ at result
  rwa [he] at result

set_option maxHeartbeats 4700000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- A reference whose physical density is constant in time has the same
spatial value in the Bochner coordinate as at the initial trace. -/
theorem periodicStationaryReference_value_initial
    (p : PeriodicSobolevTimeAlgebra hT s)
    (hp : ∀ (t : ↥(Icc 0 T)) (z : PeriodicUnitCell),
      PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) p =
        PeriodicSobolevTimeAlgebra.evalAlgHom (⟨0,left_mem_Icc.mpr hT⟩,z) p) :
    ∀ᵐ t ∂μ T,
      periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2) (p.toGraph.val.2 t) =
        periodicSobolevHnRestrict 1 1 (Nat.le_succ s) (p.toGraph.val.1 ⟨0,left_mem_Icc.mpr hT⟩) := by
  let j : H (s+2) →L[ℝ] H (s+1) := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  let k : H (s+1) →L[ℝ] H s := periodicSobolevHnRestrict 1 1 (Nat.le_succ s)
  let t₀ : ↥(Icc (0 : ℝ) T) := ⟨0,left_mem_Icc.mpr hT⟩
  let tr := p.toGraph.val.1
  have s₀ : 4 ≤ s := Fact.out
  let E := periodicUnitSobolevToContinuous (show 2 ≤ s+1 by omega)
  have trace (t : ↥(Icc 0 T)) : tr t = tr t₀ := by
    apply periodicUnitSobolevToContinuous_injective (show 2 ≤ s+1 by omega)
    ext z
    exact hp t z
  have eq := (Analysis.mem_timeContinuousImageGraph_iff hT j tr p.toGraph.val.2).mp p.toGraph.prop
  filter_upwards [eq] with t ht
  change tr (Analysis.clampTimeInterval hT t) = j (p.toGraph.val.2 t) at ht
  change k (j (p.toGraph.val.2 t)) = k (tr t₀)
  rw [← ht, trace]

set_option maxHeartbeats 6700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The stationary reference with its compensating source yields the
unforced primitive equation after restricting to the initial cutoff interval. -/
theorem periodicStationaryRecalibration_unforced_initialPrimitive
    {τ : ℝ} (hτT : τ ≤ T) {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (K : D →L[ℝ] Fin 5 → PeriodicSobolevTimeAlgebra hT s)
    (a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s)
    (g : C(↥(Icc 0 T), H s)) (f : Y T s)
    (u : periodicRenormalizedHigherEnergyGraph hT s) (d : D)
    (hp : ∀ (t : ↥(Icc 0 T)) (z : PeriodicUnitCell),
      PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) p =
        PeriodicSobolevTimeAlgebra.evalAlgHom (⟨0,left_mem_Icc.mpr hT⟩,z) p)
    (hg : periodicSourceOnSumIncrements K a v p ρ η b sqrtc 0 =ᵐ[μ T]
      fun t => g (Analysis.clampTimeInterval hT t))
    (hf : f =ᵐ[μ T] (Ioc 0 τ).indicator (fun t => g (Analysis.clampTimeInterval hT t)))
    (hzero : Analysis.centeredSourceResidual (periodicRenormalizedRate hT s)
      (periodicSourceOnSumIncrements K a v p ρ η b sqrtc) u d = f) :
    let p₀ := periodicSobolevHnRestrict 1 1 (Nat.le_succ s) (p.toGraph.val.1 ⟨0,left_mem_Icc.mpr hT⟩)
    let w := Analysis.initialIntervalLpRestriction (H (s+2)) hτT
      (p + periodicRenormalizedState hT s u).toGraph.val.2
    let src := Analysis.initialIntervalLpRestriction (H s) hτT
      (periodicSourceOnSumIncrements K a v p ρ η b sqrtc (WithLp.toLp 1 (u,d)))
    ∀ᵐ t ∂μ τ,
      periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2) (w t) =
        p₀ + ∫ r in 0..t, src r ∂μ τ := by
  intro p₀ w src
  let J := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  let U := periodicRenormalizedToOriginal hT s u
  let Uτ := periodicHigherInitialGraphRestriction hτT s U
  let R := Analysis.initialIntervalLpRestriction (H (s+2)) hτT
  let Rp := R p.toGraph.val.2
  let L := Analysis.initialIntervalLpRestriction (H s) hτT
  let N := periodicSourceOnSumIncrements K a v p ρ η b sqrtc
  let rate := periodicRenormalizedRate hT s
  let z : PeriodicStateDataIncrements hT s D := WithLp.toLp 1 (u,d)
  have hm : μ τ ≤ μ T := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hτT)
  have hp0 (t : ℝ) (ht : Rp t = p.toGraph.val.2 t) (h : J (p.toGraph.val.2 t) = p₀) :
      J (Rp t) = p₀ := (congrArg J ht).trans h
  have hpτ : ∀ᵐ t ∂μ τ, J (Rp t) = p₀ + ∫ r in 0..t, (0 : Y τ s) r ∂μ τ := by
    have h := ae_mono hm (periodicStationaryReference_value_initial p hp)
    have hp' := Analysis.initialIntervalLpRestriction_ae hτT p.toGraph.val.2
    have e0 := Lp.coeFn_zero (E := H s) (p := 2) (μ := μ τ)
    filter_upwards [h,hp'] with t ht ht'
    rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae e0)]
    simpa using hp0 t ht' ht
  have hr : rate u =ᵐ[μ τ] N z :=
    Analysis.rate_eq_of_centeredSourceResidual_initial_cutoff hT hτT g rate N f u d hg hf hzero
  have hrτ : Uτ.val.2 = src := by
    change L (rate u) = L (N z)
    apply Lp.ext
    exact (Analysis.initialIntervalLpRestriction_ae hτT (rate u)).trans
      (hr.trans (Analysis.initialIntervalLpRestriction_ae hτT (N z)).symm)
  have he : Rp + Uτ.val.1 = w := by
    change R p.toGraph.val.2 + R U.val.1 = R ((p + periodicRenormalizedState hT s u).toGraph.val.2)
    rw [← map_add]
    rfl
  have hu := Analysis.affinePrimitive_add_zeroTrace J 0 Rp p₀ (0 : Y τ s) Uτ hpτ
  rwa [he, hrτ, zero_add] at hu

end DufetelleMath.MathematicalFinance
