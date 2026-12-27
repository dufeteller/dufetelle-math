/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicPhysicalReferenceBranch
import DufetelleMath.MathematicalFinance.PeriodicStationaryWeight
import DufetelleMath.MathematicalFinance.PeriodicUnforcedReference

/-! A short-time analytic recalibration branch from a stationary reference. -/

open MeasureTheory Set intervalIntegral LSV
open scoped Ring

namespace DufetelleMath.MathematicalFinance

private abbrev Time (T : ℝ) := ↥(Icc 0 T)
private noncomputable abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private noncomputable abbrev X {T : ℝ} (hT : 0 ≤ T) (s : ℕ) := periodicRenormalizedHigherEnergyGraph hT s
private noncomputable abbrev D (T : ℝ) (s : ℕ) := PeriodicContinuousDataIncrements T s
private noncomputable abbrev μ (T : ℝ) := volume.restrict (Ioc 0 T)

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

/-- The non-forced primitive equation on the initial interval, with the
stationary density's prescribed trace and analytic state perturbation. -/
def HasAnalyticPeriodicInitialPrimitiveBranch
    (a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s) (R B : ℝ) : Prop :=
    let M := periodicNonlinearSourceReferenceBound p ρ η b (periodicPhysicalPriceCoefficient a v p) sqrtc
    let H₁ := (2 / R)^1 * M
    let H₂ := (4 / R)^2 * M
    let r := min (R/4) ((4*B*H₂)⁻¹)
    let d := min r (r/(4*B*H₁))
    let N := periodicSourceOnContinuousData a v p ρ η b sqrtc
    let J := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
    let p₀ := periodicSobolevHnRestrict 1 1 (Nat.le_succ s) (p.toGraph.val.1 ⟨0,left_mem_Icc.mpr hT⟩)
    ∃ (τ : ℝ) (hτT : τ ≤ T) (u : D T s → X hT s),
      0 < τ ∧
      (∀ e ∈ Metric.closedBall 0 d, u e ∈ Metric.closedBall 0 r ∧
        let w := Analysis.initialIntervalLpRestriction (H (s+2)) hτT
          (p + periodicRenormalizedState hT s (u e)).toGraph.val.2
        let src := Analysis.initialIntervalLpRestriction (H s) hτT (N (WithLp.toLp 1 (u e,e)))
        ∀ᵐ t ∂μ τ, J (w t) = p₀ + ∫ r in 0..t, src r ∂μ τ) ∧
      AnalyticOnNhd ℝ (fun e => periodicHigherInitialGraphRestriction hτT s
        (periodicRenormalizedToOriginal hT s (u e))) (Metric.ball 0 d)

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic branch retains the continuous source cutoff that compensates
for the stationary reference on its initial interval. -/
theorem exists_analytic_periodicInitialCutoffBranch
    (hTpos : 0 < T) (a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s)
    {R B : ℝ} (hR : 0 < R) (hB : 0 < B) (hR₁ : R ≤ 1)
    (ha : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hA₀ : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2)
    (hInv : (fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0).IsInvertible)
    (hInvNorm : ‖(fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0).inverse‖ ≤ B)
    (g : C(Time T, H s)) :
    let M := periodicNonlinearSourceReferenceBound p ρ η b (periodicPhysicalPriceCoefficient a v p) sqrtc
    let H₁ := (2 / R)^1 * M
    let H₂ := (4 / R)^2 * M
    let r := min (R/4) ((4*B*H₂)⁻¹)
    let d := min r (r/(4*B*H₁))
    let N := periodicSourceOnContinuousData a v p ρ η b sqrtc
    let rate := periodicRenormalizedRate hT s
    ∃ (τ : ℝ) (f : Lp (H s) 2 (μ T)) (u : D T s → X hT s),
      0 < τ ∧ τ ≤ T ∧
      f =ᵐ[μ T] (Ioc 0 τ).indicator (fun t => g (Analysis.clampTimeInterval hT t)) ∧
      (∀ e ∈ Metric.closedBall 0 d, u e ∈ Metric.closedBall 0 r ∧
        Analysis.centeredSourceResidual rate N (u e) e = f) ∧
      AnalyticOnNhd ℝ u (Metric.ball 0 d) := by
  let X₀ := X hT s
  let D₀ := D T s
  let E₀ := H s
  let Y₀ := Lp E₀ 2 (μ T)
  let _ : CompleteSpace (H s) := completeSpace_periodicSobolevHn 1 1 s
  let _ : CompleteSpace (H (s+2)) := completeSpace_periodicSobolevHn 1 1 (s+2)
  let rate : X₀ →L[ℝ] Y₀ := periodicRenormalizedRate hT s
  let N : WithLp 1 (X₀ × D₀) → Y₀ := periodicSourceOnContinuousData a v p ρ η b sqrtc
  let M := periodicNonlinearSourceReferenceBound p ρ η b (periodicPhysicalPriceCoefficient a v p) sqrtc
  let H₁ := (2 / R)^1 * M
  let H₂ := (4 / R)^2 * M
  have hM : 0 < M := by
    dsimp only [M, periodicNonlinearSourceReferenceBound, BanachLSV.nonlinearSourceReferenceBound]
    positivity
  have h₁ : 0 < H₁ := by dsimp only [H₁]; positivity
  have h₂ : 0 < H₂ := by dsimp only [H₂]; positivity
  obtain ⟨hN,hk⟩ := analyticOnNhd_and_cauchy_periodicSourceOnContinuousData (hT := hT) (s := s)
    a v p ρ η b sqrtc hR hR₁ ha hv hq hA₀
  have hEq := periodicCenteredSourceResidualStateDerivative_eq (hT := hT) (s := s) a v p ρ η b sqrtc
    ((hN 0 (Metric.mem_ball_self hR)).differentiableAt)
  have hA : (Analysis.centeredSourceResidualStateDerivative rate N 0 0).IsInvertible := hEq.symm ▸ hInv
  have hAnorm : ‖(Analysis.centeredSourceResidualStateDerivative rate N 0 0).inverse‖ ≤ B := hEq.symm ▸ hInvNorm
  exact
    @Analysis.exists_analytic_centeredSourceResidual_initial_cutoff E₀
      (inferInstance : NormedAddCommGroup E₀) (inferInstance : NormedSpace ℝ E₀) X₀ D₀
      (inferInstance : NormedAddCommGroup X₀) (inferInstance : NormedSpace ℝ X₀)
      (inferInstance : CompleteSpace X₀)
      (inferInstance : NormedAddCommGroup D₀) (inferInstance : NormedSpace ℝ D₀)
      (inferInstance : CompleteSpace D₀) (inferInstance : CompleteSpace E₀)
      T hTpos g rate N R B H₁ H₂ hR hB h₁ h₂ hN
      (fun z hz => by simpa only [norm_iteratedFDeriv_one, Nat.cast_one, mul_one] using hk 1 (by decide) z hz)
      (fun z hz => by simpa only [Nat.cast_ofNat, show (2 : ℝ)*2 = 4 by norm_num] using hk 2 (by decide) z hz)
      hA hAnorm

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The periodic source with a stationary reference and a continuous value at
zero yields a short-time analytic solution of the unforced primitive equation. -/
theorem exists_analytic_periodicInitialPrimitiveBranch
    (hTpos : 0 < T) (a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s)
    {R B : ℝ} (hR : 0 < R) (hB : 0 < B) (hR₁ : R ≤ 1)
    (ha : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hA₀ : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2)
    (hInv : (fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0).IsInvertible)
    (hInvNorm : ‖(fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0).inverse‖ ≤ B)
    (g : C(Time T, H s))
    (hg : periodicSourceOnContinuousData a v p ρ η b sqrtc 0 =ᵐ[μ T]
      fun t => g (Analysis.clampTimeInterval hT t))
    (hp : ∀ (t : Time T) (z : PeriodicUnitCell), PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) p =
      PeriodicSobolevTimeAlgebra.evalAlgHom (⟨0,left_mem_Icc.mpr hT⟩,z) p) :
    HasAnalyticPeriodicInitialPrimitiveBranch a v p ρ η b sqrtc R B := by
  let D₀ := D T s
  obtain ⟨τ,f,u,hτ,hτT,hf,hsol,hu⟩ :=
    exists_analytic_periodicInitialCutoffBranch (hT := hT) (s := s)
      hTpos a v p ρ η b sqrtc hR hB hR₁ ha hv hq hA₀ hInv hInvNorm g
  refine ⟨τ,hτT,u,hτ,?_,?_⟩
  · intro e he
    obtain ⟨hstate,hsol⟩ := hsol e he
    refine ⟨hstate, ?_⟩
    let K : D₀ →L[ℝ] Fin 5 → PeriodicSobolevTimeAlgebra hT s := periodicContinuousDataCoordinates
    exact @periodicStationaryRecalibration_unforced_initialPrimitive T hT s (inferInstance : Fact (4 ≤ s))
      τ hτT D₀ (inferInstance : NormedAddCommGroup D₀) (inferInstance : NormedSpace ℝ D₀)
      K a v p ρ η b sqrtc g f (u e) e hp hg hf hsol
  · intro e he
    let R₀ := (periodicHigherInitialGraphRestriction hτT s).comp (periodicRenormalizedToOriginal hT s)
    exact AnalyticAt.comp (f := u) (R₀.analyticAt (u e)) (hu e he)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth physical reference whose density is the prescribed stationary
initial density yields a short-time, unforced analytic primitive branch. -/
theorem exists_analytic_periodicStationaryRecalibration
    (hTpos : 0 < T) (d : Time T → TorusLSVData)
    (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d)
    (hstat : ∀ (t : Time T) (z : ℝ × ℝ), (d t).p z = (d ⟨0,left_mem_Icc.mpr hT⟩).p z)
    {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t z, |(d t).rho z| ≤ ρmax) :
    ∃ a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s,
      (∀ tx : Time T × PeriodicUnitCell,
        let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
        let q := d tx.1
        let z := tx.2.val
        ev a = q.a z.1 ∧ ev v = q.V z ∧ ev p = q.p z ∧ ev ρ = q.rho z ∧
          ev η = q.eta z.2 ∧ ev b = q.b z.2) ∧
      ∃ (R B : ℝ), 0 < R ∧ 0 < B ∧ PeriodicPhysicalSourceRadius a v p R ∧
        HasAnalyticPeriodicInitialPrimitiveBranch a v p ρ η b sqrtc R B := by
  obtain ⟨π,mπ,hmπ,hπ,hlow,hderiv⟩ := exists_periodicStationaryConditionalDensity hT d hx hy hstat
  obtain ⟨a,v,p,ρ,η,b,sqrtc,hfields,_,_,_,_,_,_,_,R,B,_,hR,hB,_,hRad,_,hInv,g,hg⟩ :=
    exists_periodicPhysicalReference_sourceSetup (hT := hT) (s := s) d hx hy hd hρmax hρ π
      (fun _ _ => 0) hπ hmπ (fun t _ => hlow t) (Bπ := 0)
      (fun t _ z => ⟨hderiv t z, by simp⟩)
  have hp (t : Time T) (z : PeriodicUnitCell) :
      PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) p =
        PeriodicSobolevTimeAlgebra.evalAlgHom (⟨0,left_mem_Icc.mpr hT⟩,z) p :=
    ((hfields (t,z)).2.2.1.trans (hstat t z.val)).trans (hfields (⟨0,left_mem_Icc.mpr hT⟩,z)).2.2.1.symm
  have branch : HasAnalyticPeriodicInitialPrimitiveBranch a v p ρ η b sqrtc R B :=
    exists_analytic_periodicInitialPrimitiveBranch (hT := hT) (s := s) hTpos a v p ρ η b sqrtc
      hR hB hRad.le_one hRad.local_variance hRad.factor_variance hRad.density_average
      hRad.weighted_average hInv.invertible hInv.norm_le g hg hp
  exact ⟨a,v,p,ρ,η,b,sqrtc,hfields,R,B,hR,hB,hRad,branch⟩

/-- Keep each coefficient path and replace the density by its time-zero value. -/
def periodicStationaryReferenceFromInitial {T : ℝ} (hT : 0 ≤ T) (d : Time T → TorusLSVData)
    (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1) (t : Time T) : TorusLSVData :=
  let t₀ : Time T := ⟨0,left_mem_Icc.mpr hT⟩
  { d t with
    p := (d t₀).p
    sp := (d t₀).sp
    pp := (d t₀).pp
    per_p := by simpa only [hx t, hy t, hx t₀, hy t₀] using (d t₀).per_p }

/-- Freezing the reference density at its initial value preserves the joint
spatial jet regularity required by the periodic tangent. -/
theorem periodicStationaryReferenceFromInitial_primitiveContinuity {T : ℝ} (hT : 0 ≤ T)
    (d : Time T → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    {k : ℕ} (hd : TangentHigherPrimitiveContinuity k d) :
    TangentHigherPrimitiveContinuity k (periodicStationaryReferenceFromInitial hT d hx hy) :=
  ⟨hd.density.pullback (fun _ : Time T => ⟨0,left_mem_Icc.mpr hT⟩) continuous_const,
    hd.variance, hd.correlation, hd.localVariance, hd.volatility, hd.drift⟩


set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Use the prescribed initial density independently of the subsequent
reference density values, keeping the five physical coefficient paths. -/
theorem exists_analytic_periodicRecalibration_fromInitial
    (hTpos : 0 < T) (d : Time T → TorusLSVData)
    (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d)
    {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t z, |(d t).rho z| ≤ ρmax) :
    ∃ a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s,
      (∀ tx : Time T × PeriodicUnitCell,
        let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
        let q := d tx.1
        let z := tx.2.val
        ev a = q.a z.1 ∧ ev v = q.V z ∧ ev p = (d ⟨0,left_mem_Icc.mpr hT⟩).p z ∧
          ev ρ = q.rho z ∧ ev η = q.eta z.2 ∧ ev b = q.b z.2) ∧
      ∃ (R B : ℝ), 0 < R ∧ 0 < B ∧ PeriodicPhysicalSourceRadius a v p R ∧
        HasAnalyticPeriodicInitialPrimitiveBranch a v p ρ η b sqrtc R B := by
  let ref := periodicStationaryReferenceFromInitial hT d hx hy
  have hstat (t : Time T) (z : ℝ × ℝ) :
      (ref t).p z = (ref ⟨0,left_mem_Icc.mpr hT⟩).p z := rfl
  have href : TangentHigherPrimitiveContinuity (s+2) ref :=
    periodicStationaryReferenceFromInitial_primitiveContinuity hT d hx hy hd
  exact exists_analytic_periodicStationaryRecalibration (hT := hT) (s := s)
    hTpos ref hx hy href hstat hρmax hρ

end DufetelleMath.MathematicalFinance
