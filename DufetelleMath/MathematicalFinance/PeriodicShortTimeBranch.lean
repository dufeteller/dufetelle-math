/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicStationaryRecalibration
import DufetelleMath.MathematicalFinance.PeriodicNativeSourceRestriction
import DufetelleMath.MathematicalFinance.PeriodicShortTimeAdmissibility

/-! Analytic short-time periodic recalibration for data on the short cylinder. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped Ring

namespace DufetelleMath.MathematicalFinance

private abbrev Z {T : ℝ} (hT : 0 ≤ T) (s : ℕ) := PeriodicSobolevTimeAlgebra hT s
private noncomputable abbrev X {T : ℝ} (hT : 0 ≤ T) (s : ℕ) :=
  periodicRenormalizedHigherEnergyGraph hT s
private noncomputable abbrev D (T : ℝ) (s : ℕ) := PeriodicContinuousDataIncrements T s
private noncomputable abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private noncomputable abbrev μ (T : ℝ) := volume.restrict (Ioc 0 T)
private abbrev Time (T : ℝ) := ↥(Icc 0 T)

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private theorem data_mem_closedBall_iff {E : Type*} [NormedAddCommGroup E]
    (x : E) (r : ℝ) : x ∈ Metric.closedBall 0 r ↔ ‖x‖ ≤ r :=
  mem_closedBall_zero_iff

/-- A short-interval branch in the intrinsic data and the zero-trace state
graph. The state rate is the exact physical source on the short cylinder. -/
def HasAnalyticPeriodicShortTimeBranch
    (a v p ρ η b sqrtc : Z hT s) (R B : ℝ) : Prop :=
  let M := periodicNonlinearSourceReferenceBound p ρ η b
    (periodicPhysicalPriceCoefficient a v p) sqrtc
  let H₁ := (2 / R)^1 * M
  let H₂ := (4 / R)^2 * M
  let r := min (R/4) ((4*B*H₂)⁻¹)
  let d := min r (r/(4*B*H₁))
  ∃ (τ : ℝ) (hτ : 0 < τ) (hτT : τ ≤ T) (u : D τ s → X hτ.le s),
    let L := periodicTimeAlgebraInitialRestriction (hτ := hτ.le) (hT := hT) (s := s) hτT
    let ε := d / (periodicContinuousDataScale T s / periodicContinuousDataScale τ s)
    0 < ε ∧ AnalyticOnNhd ℝ u (Metric.ball 0 ε) ∧
      ∀ e ∈ Metric.closedBall 0 ε,
        (periodicRenormalizedRate hτ.le s (u e) =
          periodicSourceOnContinuousData (L a) (L v) (L p) (L ρ) (L η) (L b) (L sqrtc)
            (WithLp.toLp 1 (u e,e))) ∧
        ∀ t : Time τ,
          let tr := periodicHigherContinuousTrace hτ.le s
            (periodicRenormalizedToOriginal hτ.le s (u e)) t
          (∫ y, tr.val ⟨(0,0),by simp⟩ y ∂((cellMeasure 1).prod (cellMeasure 1))) = 0

/-- An analytic short branch whose physical fields are admissible throughout its ball. -/
def HasAdmissibleAnalyticPeriodicShortTimeBranch
    (a v p ρ η b sqrtc : Z hT s) (R B : ℝ) : Prop :=
  let M := periodicNonlinearSourceReferenceBound p ρ η b
    (periodicPhysicalPriceCoefficient a v p) sqrtc
  let H₁ := (2 / R)^1 * M
  let H₂ := (4 / R)^2 * M
  let r := min (R/4) ((4*B*H₂)⁻¹)
  let d := min r (r/(4*B*H₁))
  ∃ (τ : ℝ) (hτ : 0 < τ) (hτT : τ ≤ T) (u : D τ s → X hτ.le s),
    let L := periodicTimeAlgebraInitialRestriction (hτ := hτ.le) (hT := hT) (s := s) hτT
    let ε := d / (periodicContinuousDataScale T s / periodicContinuousDataScale τ s)
    0 < ε ∧ AnalyticOnNhd ℝ u (Metric.ball 0 ε) ∧
      ∀ e ∈ Metric.closedBall 0 ε,
        (periodicRenormalizedRate hτ.le s (u e) =
          periodicSourceOnContinuousData (L a) (L v) (L p) (L ρ) (L η) (L b) (L sqrtc)
            (WithLp.toLp 1 (u e,e))) ∧
        (∀ t : Time τ,
          let tr := periodicHigherContinuousTrace hτ.le s
            (periodicRenormalizedToOriginal hτ.le s (u e)) t
          (∫ y, tr.val ⟨(0,0),by simp⟩ y ∂((cellMeasure 1).prod (cellMeasure 1))) = 0) ∧
        ∀ tx : Time τ × PeriodicUnitCell,
          let ev := PeriodicSobolevTimeAlgebra.evalAlgHom (hT := hτ.le) (s := s) tx
          let K : D τ s →L[ℝ] Fin 5 → Z hτ.le s := periodicContinuousDataCoordinates
          let δ := periodicSumNormIncrements K (WithLp.toLp 1 (u e,e))
          0 < ev (L p + δ 0) ∧ 0 < ev (L a + δ 1) ∧ 0 < ev (L v + δ 2) ∧
            0 < ev (L η + δ 4) ∧ |ev (L ρ + δ 3)| < 1

private def HasAnalyticPeriodicShortTimeWitness
    (a v p ρ η b sqrtc : Z hT s) (R B : ℝ) : Prop :=
  let M := periodicNonlinearSourceReferenceBound p ρ η b
    (periodicPhysicalPriceCoefficient a v p) sqrtc
  let H₁ := (2 / R)^1 * M
  let H₂ := (4 / R)^2 * M
  let r := min (R/4) ((4*B*H₂)⁻¹)
  let d := min r (r/(4*B*H₁))
  ∃ (τ : ℝ) (hτ : 0 < τ) (hτT : τ ≤ T) (u : D T s → X hT s),
    let L := periodicTimeAlgebraInitialRestriction (hτ := hτ.le) (hT := hT) (s := s) hτT
    let c := periodicContinuousDataScale T s / periodicContinuousDataScale τ s
    let ε := d / c
    let E : D τ s →L[ℝ] D T s := periodicEncodedInitialExtension hτ.le T s
    let Q : X hT s →L[ℝ] X hτ.le s := periodicRenormalizedInitialGraphRestriction hτT s
    let w (e : D τ s) : X hτ.le s := Q (u (E e))
    0 < ε ∧ AnalyticOnNhd ℝ w (Metric.ball 0 ε) ∧
      ∀ e ∈ Metric.closedBall 0 ε,
        ‖u (E e)‖ + c * ‖e‖ ≤ R ∧
        (periodicRenormalizedRate hτ.le s (w e) =
          periodicSourceOnContinuousData (L a) (L v) (L p) (L ρ) (L η) (L b) (L sqrtc)
            (WithLp.toLp 1 (w e,e))) ∧
        ∀ t : Time τ,
          let tr := periodicHigherContinuousTrace hτ.le s
            (periodicRenormalizedToOriginal hτ.le s (w e)) t
          (∫ y, tr.val ⟨(0,0),by simp⟩ y ∂((cellMeasure 1).prod (cellMeasure 1))) = 0

set_option maxHeartbeats 7800000 in
set_option synthInstance.maxHeartbeats 165000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a stationary periodic reference, short-time recalibration defines
an analytic solution with data given on the shorter interval itself. -/
private theorem exists_analytic_periodicShortTimeWitness
    (hTpos : 0 < T) (a v p ρ η b sqrtc : Z hT s) {R B : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hRad : PeriodicPhysicalSourceRadius a v p R)
    (ha : IsUnit a) (hv : IsUnit v) (hq : IsUnit (periodicPriceFibreAverage p))
    (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (hInv : PeriodicPhysicalResidualInverseBound a v p ρ η b sqrtc B)
    (g : C(Time T,H s))
    (hg : periodicSourceOnContinuousData a v p ρ η b sqrtc 0 =ᵐ[μ T]
      fun t => g (Analysis.clampTimeInterval hT t)) :
    HasAnalyticPeriodicShortTimeWitness a v p ρ η b sqrtc R B := by
  let M := periodicNonlinearSourceReferenceBound p ρ η b
    (periodicPhysicalPriceCoefficient a v p) sqrtc
  let H₁ := (2 / R)^1 * M
  let H₂ := (4 / R)^2 * M
  let r := min (R/4) ((4*B*H₂)⁻¹)
  let d := min r (r/(4*B*H₁))
  have hM : 0 < M := by
    dsimp only [M, periodicNonlinearSourceReferenceBound, BanachLSV.nonlinearSourceReferenceBound]
    positivity
  have h₁ : 0 < H₁ := by dsimp only [H₁]; positivity
  have h₂ : 0 < H₂ := by dsimp only [H₂]; positivity
  have hr : 0 < r := lt_min (by positivity) (inv_pos.mpr (by positivity))
  have hd : 0 < d := lt_min hr (div_pos hr (by positivity))
  obtain ⟨τ,f,u,hτ,hτT,hf,hsol,hu⟩ :=
    exists_analytic_periodicInitialCutoffBranch (hT := hT) (s := s)
      hTpos a v p ρ η b sqrtc hR hB hRad.le_one hRad.local_variance
      hRad.factor_variance hRad.density_average hRad.weighted_average hInv.invertible hInv.norm_le g
  let c := periodicContinuousDataScale T s / periodicContinuousDataScale τ s
  let ε := d / c
  have hc : 0 < c := by dsimp only [c, periodicContinuousDataScale]; positivity
  let E : D τ s →L[ℝ] D T s := periodicEncodedInitialExtension hτ.le T s
  let Q : X hT s →L[ℝ] X hτ.le s := periodicRenormalizedInitialGraphRestriction hτT s
  let w (e : D τ s) : X hτ.le s := Q (u (E e))
  have hEn (e : D τ s) : ‖E e‖ = c * ‖e‖ :=
    norm_periodicEncodedInitialExtension hτ.le hτT e
  refine ⟨τ,hτ,hτT,u,div_pos hd hc,?_,?_⟩
  · intro e he
    change e ∈ Metric.ball 0 ε at he
    have hu₀ := @analyticOnNhd_periodicEncodedInitialExtension τ T hτ.le hτT s (X hT s)
      (inferInstance : NormedAddCommGroup (X hT s)) (inferInstance : NormedSpace ℝ (X hT s)) d u hu
    exact AnalyticAt.comp (f := fun x : D τ s => u (E x))
      (Q.analyticAt (u (E e))) (hu₀ e he)
  · intro e he
    change e ∈ Metric.closedBall 0 ε at he
    have heN : ‖e‖ ≤ ε := (@data_mem_closedBall_iff (D τ s)
      (inferInstance : NormedAddCommGroup (D τ s)) e ε).mp he
    have hEN : ‖E e‖ ≤ d := (hEn e).trans_le
      ((mul_comm c ‖e‖).le.trans ((le_div_iff₀ hc).mp heN))
    have he' : E e ∈ Metric.closedBall 0 d := (@data_mem_closedBall_iff (D T s)
      (inferInstance : NormedAddCommGroup (D T s)) (E e) d).mpr hEN
    obtain ⟨hstate,hsol⟩ := hsol (E e) he'
    have hz : ‖u (E e)‖ + c * ‖e‖ ≤ R := by
      rw [← hEn]
      have hstate' : ‖u (E e)‖ ≤ r := by
        exact mem_closedBall_zero_iff.mp hstate
      have hrR : r ≤ R/4 := min_le_left _ _
      have hdr : d ≤ r := min_le_left _ _
      linarith only [hstate',hEN,hrR,hdr,hR]
    let Y := Lp (H s) 2 (μ T)
    let N : WithLp 1 (X hT s × D T s) → Y := periodicSourceOnContinuousData a v p ρ η b sqrtc
    let rate : X hT s →L[ℝ] Y := periodicRenormalizedRate hT s
    let re := Analysis.initialIntervalLpRestriction (H s) hτT
    let z : WithLp 1 (X hT s × D T s) := WithLp.toLp 1 (u (E e), E e)
    have hrate := @Analysis.rate_eq_of_centeredSourceResidual_initial_cutoff (H s)
      (inferInstance : NormedAddCommGroup (H s)) (inferInstance : NormedSpace ℝ (H s)) (X hT s) (D T s)
      (inferInstance : NormedAddCommGroup (X hT s)) (inferInstance : NormedSpace ℝ (X hT s))
      (inferInstance : NormedAddCommGroup (D T s)) (inferInstance : NormedSpace ℝ (D T s))
      T τ hT hτT g rate N f (u (E e)) (E e) hg hf hsol
    have hrestrict : re (rate (u (E e))) = re (N z) := by
      apply Lp.ext
      exact (Analysis.initialIntervalLpRestriction_ae hτT (rate (u (E e)))).trans
        (hrate.trans (Analysis.initialIntervalLpRestriction_ae hτT (N z)).symm)
    have hrShort := periodicRenormalizedRate_initialRestriction (hτ := hτ.le) hτT (u (E e))
    have hNShort := periodicSourceOnContinuousData_native_initialRestriction
      hτ.le hτT a v p ρ η b sqrtc hRad ha hv hq hA (u (E e)) e hz
    refine ⟨hz,hrShort.trans (hrestrict.trans hNShort), ?_⟩
    let K : D T s →L[ℝ] Fin 5 → Z hT s := periodicContinuousDataCoordinates
    have hm := @periodicRecalibration_initial_mass_increment_eq_zero τ T hT hτ.le hτT s
      (inferInstance : Fact (4 ≤ s)) (D T s)
      (inferInstance : NormedAddCommGroup (D T s)) (inferInstance : NormedSpace ℝ (D T s))
      K a v p ρ η b sqrtc (u (E e)) (E e) hrate
    let v := periodicHigherInitialGraphRestriction hτT s (periodicRenormalizedToOriginal hT s (u (E e)))
    let Eτ := periodicRenormalizedHigherEnergyGraphEquiv hτ.le s
    have hv : periodicRenormalizedToOriginal hτ.le s (w e) = v := Eτ.apply_symm_apply v
    intro t
    let observe (x : periodicHigherEnergyGraph 1 1 τ s) :=
      let tr := periodicHigherContinuousTrace hτ.le s x t
      ∫ y, tr.val ⟨(0,0),by simp⟩ y ∂((cellMeasure 1).prod (cellMeasure 1))
    exact (congrArg observe hv).trans (hm t)

set_option maxHeartbeats 7800000 in
set_option synthInstance.maxHeartbeats 165000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a stationary periodic reference, short-time recalibration defines
an analytic solution with data given on the shorter interval itself. -/
theorem exists_analytic_periodicShortTimeBranch
    (hTpos : 0 < T) (a v p ρ η b sqrtc : Z hT s) {R B : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hRad : PeriodicPhysicalSourceRadius a v p R)
    (ha : IsUnit a) (hv : IsUnit v) (hq : IsUnit (periodicPriceFibreAverage p))
    (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (hInv : PeriodicPhysicalResidualInverseBound a v p ρ η b sqrtc B)
    (g : C(Time T,H s))
    (hg : periodicSourceOnContinuousData a v p ρ η b sqrtc 0 =ᵐ[μ T]
      fun t => g (Analysis.clampTimeInterval hT t)) :
    HasAnalyticPeriodicShortTimeBranch a v p ρ η b sqrtc R B := by
  obtain ⟨τ,hτ,hτT,u,hε,hu,hs⟩ :=
    exists_analytic_periodicShortTimeWitness (hT := hT) (s := s)
      hTpos a v p ρ η b sqrtc hR hB hRad ha hv hq hA hInv g hg
  let E : D τ s →L[ℝ] D T s := periodicEncodedInitialExtension hτ.le T s
  let Q : X hT s →L[ℝ] X hτ.le s := periodicRenormalizedInitialGraphRestriction hτT s
  exact ⟨τ,hτ,hτT,fun e => Q (u (E e)),hε,hu,fun e he => (hs e he).2⟩

set_option maxHeartbeats 7800000 in
set_option synthInstance.maxHeartbeats 165000 in
set_option backward.isDefEq.respectTransparency false in
/-- Solve with a strict physical margin throughout the short cylinder. -/
theorem exists_admissible_analytic_periodicShortTimeBranch
    (hTpos : 0 < T) (a v p ρ η b sqrtc : Z hT s) {R B : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hRad : PeriodicPhysicalSourceRadius a v p R)
    (ha : IsUnit a) (hv : IsUnit v) (hq : IsUnit (periodicPriceFibreAverage p))
    (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (hInv : PeriodicPhysicalResidualInverseBound a v p ρ η b sqrtc B)
    (g : C(Time T,H s))
    (hg : periodicSourceOnContinuousData a v p ρ η b sqrtc 0 =ᵐ[μ T]
      fun t => g (Analysis.clampTimeInterval hT t))
    {m : ℝ} (hm : 0 < m) (hRm : R ≤ m/2)
    (hmargin : ∀ tx : Time T × PeriodicUnitCell,
      let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
      m ≤ ev p ∧ m ≤ ev a ∧ m ≤ ev v ∧ m ≤ ev η ∧ |ev ρ| ≤ 1-m) :
    HasAdmissibleAnalyticPeriodicShortTimeBranch a v p ρ η b sqrtc R B := by
  obtain ⟨τ,hτ,hτT,u,hε,hu,hs⟩ :=
    exists_analytic_periodicShortTimeWitness (hT := hT) (s := s)
      hTpos a v p ρ η b sqrtc hR hB hRad ha hv hq hA hInv g hg
  let E : D τ s →L[ℝ] D T s := periodicEncodedInitialExtension hτ.le T s
  let Q : X hT s →L[ℝ] X hτ.le s := periodicRenormalizedInitialGraphRestriction hτT s
  refine ⟨τ,hτ,hτT,fun e => Q (u (E e)),hε,hu,?_⟩
  intro e he
  obtain ⟨hz,heq,hmass⟩ := hs e he
  exact ⟨heq,hmass,periodicShortTimeIncrements_eval_admissible
    hτ.le hτT p a v ρ η hm hmargin (u (E e)) e (hz.trans hRm)⟩

/-- Forget physical admissibility while keeping the same analytic solution. -/
theorem HasAdmissibleAnalyticPeriodicShortTimeBranch.hasAnalyticBranch
    {a v p ρ η b sqrtc : Z hT s} {R B : ℝ}
    (h : HasAdmissibleAnalyticPeriodicShortTimeBranch a v p ρ η b sqrtc R B) :
    HasAnalyticPeriodicShortTimeBranch a v p ρ η b sqrtc R B := by
  obtain ⟨τ,hτ,hτT,u,hε,hu,hs⟩ := h
  exact ⟨τ,hτ,hτT,u,hε,hu,fun e he => ⟨(hs e he).1,(hs e he).2.1⟩⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 155000 in
set_option backward.isDefEq.respectTransparency false in
/-- The prescribed smooth initial density and the five physical coefficient
paths produce an analytic recalibration on one common short cylinder. -/
theorem exists_admissible_analytic_periodicShortTimeRecalibration_fromInitial
    (hTpos : 0 < T) (d : Time T → TorusLSVData)
    (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d)
    {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t z, |(d t).rho z| ≤ ρmax) :
    ∃ a v p ρ η b sqrtc : Z hT s,
      (∀ tx : Time T × PeriodicUnitCell,
        let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
        let q := d tx.1
        let z := tx.2.val
        ev a = q.a z.1 ∧ ev v = q.V z ∧ ev p = (d ⟨0,left_mem_Icc.mpr hT⟩).p z ∧
          ev ρ = q.rho z ∧ ev η = q.eta z.2 ∧ ev b = q.b z.2) ∧
      ∃ (R B : ℝ), 0 < R ∧ 0 < B ∧ PeriodicPhysicalSourceRadius a v p R ∧
        HasAdmissibleAnalyticPeriodicShortTimeBranch a v p ρ η b sqrtc R B := by
  let ref := periodicStationaryReferenceFromInitial hT d hx hy
  have hstat (t : Time T) (z : ℝ × ℝ) :
      (ref t).p z = (ref ⟨0,left_mem_Icc.mpr hT⟩).p z := rfl
  have href : TangentHigherPrimitiveContinuity (s+2) ref :=
    periodicStationaryReferenceFromInitial_primitiveContinuity hT d hx hy hd
  obtain ⟨π,mπ,hmπ,hπ,hlow,hderiv⟩ := exists_periodicStationaryConditionalDensity hT ref hx hy hstat
  obtain ⟨a,v,p,ρ,η,b,sqrtc,hfields,ha,hv,hq,hA,_,_,m,R,B,hm,hR,hB,hRm,hRad,hmargin,hInv,g,hg⟩ :=
    exists_periodicPhysicalReference_sourceSetup (hT := hT) (s := s) ref hx hy href hρmax hρ π
      (fun _ _ => 0) hπ hmπ (fun t _ => hlow t) (Bπ := 0)
      (fun t _ z => ⟨hderiv t z, by simp⟩)
  have hb := exists_admissible_analytic_periodicShortTimeBranch (hT := hT) (s := s)
    hTpos a v p ρ η b sqrtc hR hB hRad ha hv hq hA hInv g hg hm hRm hmargin
  exact ⟨a,v,p,ρ,η,b,sqrtc,hfields,R,B,hR,hB,hRad,hb⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 155000 in
set_option backward.isDefEq.respectTransparency false in
/-- The prescribed smooth initial density and the five physical coefficient
paths produce an analytic recalibration on one common short cylinder. -/
theorem exists_analytic_periodicShortTimeRecalibration_fromInitial
    (hTpos : 0 < T) (d : Time T → TorusLSVData)
    (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d)
    {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t z, |(d t).rho z| ≤ ρmax) :
    ∃ a v p ρ η b sqrtc : Z hT s,
      (∀ tx : Time T × PeriodicUnitCell,
        let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
        let q := d tx.1
        let z := tx.2.val
        ev a = q.a z.1 ∧ ev v = q.V z ∧ ev p = (d ⟨0,left_mem_Icc.mpr hT⟩).p z ∧
          ev ρ = q.rho z ∧ ev η = q.eta z.2 ∧ ev b = q.b z.2) ∧
      ∃ (R B : ℝ), 0 < R ∧ 0 < B ∧ PeriodicPhysicalSourceRadius a v p R ∧
        HasAnalyticPeriodicShortTimeBranch a v p ρ η b sqrtc R B := by
  obtain ⟨a,v,p,ρ,η,b,sqrtc,hfields,R,B,hR,hB,hRad,hb⟩ :=
    exists_admissible_analytic_periodicShortTimeRecalibration_fromInitial (hT := hT) (s := s)
      hTpos d hx hy hd hρmax hρ
  exact ⟨a,v,p,ρ,η,b,sqrtc,hfields,R,B,hR,hB,hRad,hb.hasAnalyticBranch⟩

end DufetelleMath.MathematicalFinance
