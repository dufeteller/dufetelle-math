/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixClosedGraphPath
import DufetelleMath.MathematicalFinance.TangentAppendixGraphComparison

/-! Explicit Appendix A estimates for the physical higher parabolic graph. -/

open Filter MeasureTheory Set LSV

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev H (k : ℕ) := periodicSobolevHn 1 1 k
private noncomputable abbrev X := PeriodicRectangleL2 1 1
private noncomputable abbrev timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)
private abbrev Cell := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

private noncomputable def coordinate {k : ℕ} (a : PeriodicDerivativeIndex k) : H k →L[ℝ] X :=
  (ContinuousLinearMap.proj a).comp (H k).subtypeL

/-- The squared quadratic gradient norm of a square-integrable higher
Sobolev state is integrable. -/
theorem integrable_tangentAppendixClosedGradientNorm_sq (k : ℕ) {μ : Measure ℝ}
    {u : ℝ → H (k+1)} (hu : MemLp u 2 μ) :
    Integrable (fun t => tangentAppendixClosedGradientNorm k (u t) ^ 2) μ := by
  let Dx := periodicSobolevHnDx 1 1 k
  let Dy := periodicSobolevHnDy 1 1 k
  have eq (t : ℝ) : tangentAppendixClosedGradientNorm k (u t) ^ 2 =
      ∑ a : PeriodicDerivativeIndex k, (‖(Dx (u t)).val a‖^2 + ‖(Dy (u t)).val a‖^2) := by
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  simp_rw [eq]
  refine integrable_finsetSum _ fun a _ => ?_
  have X : MemLp (fun t => ‖(Dx (u t)).val a‖) 2 μ :=
    (hu.continuousLinearMap_comp ((coordinate a).comp Dx)).norm
  have Y : MemLp (fun t => ‖(Dy (u t)).val a‖) 2 μ :=
    (hu.continuousLinearMap_comp ((coordinate a).comp Dy)).norm
  exact X.integrable_sq.add Y.integrable_sq

set_option maxHeartbeats 1300000 in
/-- The spatial energy budget implies the explicit Appendix A bounds for
a solution on the closed higher time graph. -/
theorem tangentAppendixClosedGraph_energy_bounds_of_rateBudget
    {T K g P : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hg : 0 < g) (hP : 0 < P) (s : ℕ)
    (d : ℝ → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentPrimitiveContinuity d)
    (hπ : ∀ t ∈ Icc 0 T, ∀ z ∈ Cell, (d t).p z / (d t).q z.1 ≤ P)
    (dw : ℝ → BoundedContinuousFunction (ℝ × ℝ) ℝ) (cdw : Continuous dw)
    (hw : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => tangentAppendixClosedWeight (d r)) (dw t) t)
    (C : ℝ) (hC : ∀ t ∈ Ioo 0 T, ‖dw t‖ ≤ C)
    (u : periodicHigherEnergyGraph 1 1 T s) (f : Lp (H s) 2 (timeMeasure T))
    (hf : ∀ᵐ t ∂timeMeasure T,
      f t = tangentHigherPhysicalSpatialOperator s (d t) (hx t) (hy t) (u.val.1 t) + u.val.2 t)
    (hbal : ∀ᵐ t ∂timeMeasure T,
      let A := tangentAppendixClosedStateNorm (s+1)
        (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1)) (u.val.1 t))
      let D := tangentAppendixClosedGradientNorm (s+1) (u.val.1 t)
      tangentAppendixClosedEnergyRate (d t) (hx t) (hy t) s (dw t) (u.val.1 t) (f t) / 2 +
        g * D^2 ≤ K * (A^2 + A * D + (A+D) * ‖f t‖)) :
    let tr := fun t => periodicHigherContinuousTrace hT s u (Analysis.clampTimeInterval hT t)
    let L := 4 * (K + K^2 / g + 1)
    let S := L * Real.exp (L * P * T)
    (∀ t ∈ Icc 0 T, tangentAppendixClosedStateNorm (s+1) (tr t) ^ 2 ≤ P * S * ‖f‖^2) ∧
      (∫ t in (0 : ℝ)..T, tangentAppendixClosedGradientNorm (s+1) (u.val.1 t) ^ 2) ≤
        L * (1 + T * P * S) * ‖f‖^2 / g := by
  intro tr L S
  let R : H (s+2) →L[ℝ] H (s+1) := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  let A (t : ℝ) := tangentAppendixClosedStateNorm (s+1) (tr t)
  let D (t : ℝ) := tangentAppendixClosedGradientNorm (s+1) (u.val.1 t)
  let F (t : ℝ) := ‖f t‖
  let E (t : ℝ) := tangentAppendixClosedEnergy (s+1) (tangentAppendixClosedWeight (d t)) (tr t)
  let e (t : ℝ) := 2 * tangentAppendixClosedSourceTest (d t) s (u.val.1 t) (u.val.2 t) +
    tangentAppendixClosedEnergy (s+1) (dw t) (tr t)
  have he := tangentAppendixClosedEnergy_eq_integral_on_graph hT s d hx hy hd dw cdw hw C hC u
  have ep : ∀ t ∈ Icc 0 T, E t = ∫ r in 0..t, e r := he.2.2
  have ie : IntervalIntegrable e volume 0 T := he.1
  have cE : ContinuousOn E (Icc 0 T) := by
    have cp : ContinuousOn (fun t => ∫ r in 0..t, e r) (Icc 0 T) := by
      simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval' ie left_mem_uIcc
    exact cp.congr ep
  have iD : IntervalIntegrable (fun t => D t ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (integrable_tangentAppendixClosedGradientNorm_sq (s+1) (Lp.memLp u.val.1))
  have iF : IntervalIntegrable (fun t => F t ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ((Lp.memLp f).norm.integrable_sq)
  have htEq : ∀ᵐ t ∂timeMeasure T, tr t = R (u.val.1 t) := (periodicHigherContinuousTrace_spec hT s u).2
  have hRate := tangentAppendixClosedEnergyRate_eq_timeDerivativeTest_ae (timeMeasure T)
    s d hx hy dw u.val.1 f u.val.2 hf
  have hb : ∀ᵐ t ∂timeMeasure T,
      e t / 2 + g * D t ^ 2 ≤ K * (A t ^ 2 + A t * D t + (A t + D t) * F t) := by
    filter_upwards [hbal, hRate, htEq] with t hh h_rate ht
    have idE : tangentAppendixClosedEnergyRate (d t) (hx t) (hy t) s (dw t) (u.val.1 t) (f t) = e t := by
      change _ = 2 * tangentAppendixClosedSourceTest (d t) s (u.val.1 t) (u.val.2 t) +
        tangentAppendixClosedEnergy (s+1) (dw t) (tr t)
      rw [ht]
      exact h_rate
    change tangentAppendixClosedEnergyRate (d t) (hx t) (hy t) s (dw t) (u.val.1 t) (f t) / 2 +
      g * D t ^ 2 ≤ K * (tangentAppendixClosedStateNorm (s+1) (R (u.val.1 t)) ^ 2 +
        tangentAppendixClosedStateNorm (s+1) (R (u.val.1 t)) * D t +
        (tangentAppendixClosedStateNorm (s+1) (R (u.val.1 t)) + D t) * F t) at hh
    rwa [idE, ← ht] at hh
  have hA (t : ℝ) (ht : t ∈ Icc 0 T) : A t ^ 2 ≤ P * E t :=
    tangentAppendixClosedStateNorm_sq_le_physicalEnergy (s+1) _ _ _ (hπ t ht)
  have hF : (∫ t in (0 : ℝ)..T, F t ^ 2) = ‖f‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT]
    exact Analysis.integral_sq_norm_lp f
  have hbudget := Analysis.dissipative_energy_bounds_of_integral_budget hT hK hg hP E A D F e cE iD iF ie hA ep hb
  simpa only [hF] using hbudget

/-- The maximum norm of a closed Sobolev jet is bounded by the quadratic
state norm used in the weighted identity. -/
theorem norm_periodicSobolevHn_le_tangentAppendixClosedStateNorm (k : ℕ) (u : H k) :
    ‖u‖ ≤ tangentAppendixClosedStateNorm k u := by
  unfold tangentAppendixClosedStateNorm
  change ‖u.val‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg (x := u.val) (Real.sqrt_nonneg _)).mpr fun a => ?_
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun b => ‖u.val b‖^2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ a))

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The closed Appendix A state and gradient budgets give the squared
bounds on the intermediate trace and strong value of the time graph. -/
theorem tangentAppendixClosedGraph_squared_bounds_of_energy
    {T P L S g N : ℝ} (hT : 0 ≤ T) (s : ℕ) (u : periodicHigherEnergyGraph 1 1 T s)
    (hPN : 0 ≤ P * S * N)
    (hA : ∀ t ∈ Icc 0 T, tangentAppendixClosedStateNorm (s+1)
      (periodicHigherContinuousTrace hT s u (Analysis.clampTimeInterval hT t))^2 ≤ P * S * N)
    (hD : (∫ t in (0 : ℝ)..T, tangentAppendixClosedGradientNorm (s+1) (u.val.1 t)^2) ≤
      L * (1 + T * P * S) * N / g) :
    ‖periodicHigherContinuousTrace hT s u‖^2 ≤ P * S * N ∧
      ‖u.val.1‖^2 ≤ (T * P * S + L * (1 + T * P * S) / g) * N := by
  let Tr : C(↥(Icc 0 T), H (s+1)) := periodicHigherContinuousTrace hT s u
  let R : H (s+2) →L[ℝ] H (s+1) := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  let D (t : ℝ) := tangentAppendixClosedGradientNorm (s+1) (u.val.1 t)
  let μ := timeMeasure T
  have nTr : ‖Tr‖ ≤ Real.sqrt (P * S * N) := by
    refine (ContinuousMap.norm_le Tr (Real.sqrt_nonneg _)).mpr fun t => ?_
    have he : Analysis.clampTimeInterval hT t.val = t := by
      exact Analysis.clampTimeInterval_apply_of_mem hT t.prop
    have h : tangentAppendixClosedStateNorm (s+1) (Tr (Analysis.clampTimeInterval hT t.val))^2 ≤
        P * S * N := hA t.val t.prop
    rw [he] at h
    have ho := norm_periodicSobolevHn_le_tangentAppendixClosedStateNorm (s+1) (Tr t)
    exact ho.trans (Real.le_sqrt_of_sq_le h)
  refine ⟨?_, ?_⟩
  · have hn : 0 ≤ ‖Tr‖ := (norm_nonneg _).trans
      (ContinuousMap.norm_coe_le_norm Tr ⟨0, left_mem_Icc.mpr hT⟩)
    have hb := pow_le_pow_left₀ hn nTr 2
    rwa [Real.sq_sqrt hPN] at hb
  · have hcomp (t : ℝ) : ‖u.val.1 t‖^2 ≤
        tangentAppendixClosedStateNorm (s+1) (R (u.val.1 t))^2 + D t^2 :=
      norm_periodicSobolevHn_succ_sq_le_tangentAppendixClosedNorms (s+1) (u.val.1 t)
    have hAE : ∀ᵐ t ∂μ, ‖u.val.1 t‖^2 ≤ P * S * N + D t^2 := by
      filter_upwards [(periodicHigherContinuousTrace_spec hT s u).2,
        ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht hmem
      have ht' : Tr (Analysis.clampTimeInterval hT t) = R (u.val.1 t) := ht
      have h := hcomp t
      rw [← ht'] at h
      exact h.trans (add_le_add (hA t (Ioc_subset_Icc_self hmem)) le_rfl)
    have iD : IntegrableOn (fun t => D t ^ 2) (Ioc 0 T) :=
      integrable_tangentAppendixClosedGradientNorm_sq (s+1) (Lp.memLp u.val.1)
    have hmono := integral_mono_ae ((Lp.memLp u.val.1).norm.integrable_sq)
      ((integrable_const (P * S * N)).add iD) hAE
    rw [Analysis.integral_sq_norm_lp] at hmono
    change ‖u.val.1‖^2 ≤ ∫ t, P * S * N + D t ^ 2 ∂μ at hmono
    rw [MeasureTheory.integral_add (integrable_const _) iD] at hmono
    have hconst : (∫ _t : ℝ, P * S * N ∂μ) = T * (P * S * N) := by
      change (∫ _t : ℝ, P * S * N ∂volume.restrict (Ioc 0 T)) = _
      rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ,
        Real.volume_real_Ioc_of_le hT, sub_zero, smul_eq_mul]
    have hgrad : (∫ t, D t ^ 2 ∂μ) = ∫ t in (0 : ℝ)..T, D t ^ 2 := by
      rw [intervalIntegral.integral_of_le hT]
    calc
      ‖u.val.1‖^2 ≤ (∫ _t : ℝ, P * S * N ∂μ) + ∫ t, D t ^ 2 ∂μ := hmono
      _ = T * (P * S * N) + ∫ t in (0 : ℝ)..T, D t ^ 2 := by rw [hconst, hgrad]
      _ ≤ T * (P * S * N) + L * (1 + T * P * S) * N / g := add_le_add le_rfl hD
      _ = (T * P * S + L * (1 + T * P * S) / g) * N := by ring

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The physical higher parabolic operator is the spatial form plus the
closed graph's weak time derivative, almost everywhere in time. -/
theorem tangentHigherPhysicalParabolicOperator_coe {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P] {T : ℝ}
    (hT : 0 ≤ T) (s : ℕ) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d) (p : P)
    (u : periodicHigherEnergyGraph 1 1 T s) :
    (tangentHigherPhysicalParabolicOperator hT s d hx hy hd p u : ℝ → H s)
      =ᵐ[volume.restrict (Ioc 0 T)] fun t =>
      tangentHigherPhysicalTimePath hT s d hx hy hd p t (u.val.1 t) + u.val.2 t := by
  let A := tangentHigherPhysicalTimePath hT s d hx hy hd p
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let J : H (s+2) →L[ℝ] H s := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  change Analysis.timeEnergyOperatorPath (μ := μ) J 0 A u =ᵐ[μ] fun t => A t (u.val.1 t) + u.val.2 t
  let U : Analysis.zeroTraceTimeGraph (μ := μ) J 0 := u
  have h := @Analysis.timeEnergyOperatorPath_coe (H (s+2)) (H s)
    (inferInstanceAs (NormedAddCommGroup (H (s+2)))) (inferInstanceAs (NormedSpace ℝ (H (s+2))))
    (inferInstanceAs (NormedAddCommGroup (H s))) (inferInstanceAs (NormedSpace ℝ (H s)))
    μ inferInstance inferInstance J 0 A U
  exact h

set_option maxHeartbeats 2700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform physical coefficient bounds give the explicit Appendix A
trace, value and strong sum estimates for the physical higher parabolic
operator on the closed zero-marginal graph. -/
theorem tangentAppendixClosedGraph_physical_strong_bound {Pth : Type*}
    [TopologicalSpace Pth] [FirstCountableTopology Pth] [LocallyCompactSpace Pth]
    {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (d₀ : Pth × ↥(Icc 0 T) → TorusLSVData)
    (hx₀ : ∀ q, (d₀ q).Lx = 1) (hy₀ : ∀ q, (d₀ q).Ly = 1)
    (hd₀ : TangentHigherPrimitiveContinuity (s+2) d₀) (p : Pth)
    (Bₗ : Fin 6 → ℝ) (hBₗ : ∀ i, 0 ≤ Bₗ i)
    (hjets : ∀ t (i : Fin 6) (α : PeriodicDerivativeIndex (s+2)) (z : ↥Cell),
      ‖mixedPartial (α.val.1.val,α.val.2.val)
        (tangentHigherSmoothCoefficients (d₀ (p,t)) (hx₀ (p,t)) (hy₀ (p,t)) i).val z.val‖ ≤ Bₗ i)
    (ρmax a₀ m₀ η₀ P J₀ M₀ M : ℝ) (hρmax : ρmax < 1) :
    let d (t : ℝ) := d₀ (p, Analysis.clampTimeInterval hT t)
    ∀ (_hρ : ∀ t ∈ Icc 0 T, ∀ z, |(d t).rho z| ≤ ρmax)
    (_ha₀ : 0 < a₀) (_hm₀ : 0 < m₀) (_hη₀ : 0 < η₀) (_hP : 0 < P) (_hJ₀ : 0 < J₀)
    (_ha : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ (d t).a x)
    (_hη : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (0 : ℝ) 1, η₀ ≤ (d t).eta y)
    (_hm : ∀ t ∈ Icc 0 T, ∀ z ∈ Cell, m₀ ≤ (d t).w z)
    (_hπ : ∀ t ∈ Icc 0 T, ∀ z ∈ Cell, (d t).p z / (d t).q z.1 ≤ P)
    (_hJ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, ((d t).p (x,y) / (d t).q x) * ((d t).w (x,y))⁻¹) ≤ J₀)
    (_hM₀ : ∀ t ∈ Icc 0 T, ∀ z ∈ Cell, |(d t).w z| ≤ M₀)
    (_hM : ∀ t ∈ Icc 0 T, ∀ z ∈ Cell, |partialY (tangentMixedMultiplier (d t)) z| ≤ M)
    (B : Fin 9 → ℕ → ℕ → ℝ)
    (_hB : ∀ t ∈ Icc 0 T, ∀ l i j, i + j ≤ s+1 → ∀ z ∈ Cell,
      |mixedPartial (i,j) (fun w => tangentCurrentCoefficientVector (d t) w l) z| ≤ B l i j)
    (W τ P₀ : ℝ) (_hW : 0 ≤ W) (_hτ : 0 ≤ τ)
    (_hP₀ : ∀ t ∈ Icc 0 T, periodicPhysicalPrincipalFluxBound (d t) ≤ P₀)
    (_hw : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂rectangleMeasure 1 1, |tangentInverseFibreDensity (d t) z| ≤ W)
    (_hwx : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂rectangleMeasure 1 1, |partialX (tangentInverseFibreDensity (d t)) z| ≤ W)
    (_hwy : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂rectangleMeasure 1 1, |partialY (tangentInverseFibreDensity (d t)) z| ≤ W)
    (dw : ℝ → BoundedContinuousFunction (ℝ × ℝ) ℝ) (_cdw : Continuous dw)
    (_hwd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => tangentAppendixClosedWeight (d r)) (dw t) t)
    (_hτd : ∀ t ∈ Ioo 0 T, ‖dw t‖ ≤ τ)
    (u : periodicHigherEnergyGraph 1 1 T s)
    (_ : ∀ᵐ t ∂timeMeasure T, periodicHigherFibreProjection (s+2) (u.val.1 t) = 0),
    let f := tangentHigherPhysicalParabolicOperator hT s d₀ hx₀ hy₀ hd₀ p u
    let k := s+1
    let g₀ := tangentAppendixGradientCoefficient (1 - ρmax) P a₀ m₀ J₀ η₀
    let K := tangentAppendixEnergyCoefficient W P₀ (tangentPhysicalFluxRemainderBudget k B)
      (tangentAppendixSourceFactor k) (M₀ * M) τ
    let L := 4 * (K + K^2 / g₀ + 1)
    let S := L * Real.exp (L * P * T)
    let Cₜ := P * S
    let Cᵤ := T * P * S + L * (1 + T * P * S) / g₀
    let Kₗ := tangentHigherSpatialCoefficientBound (fun i => (2 : ℝ)^(s+2) * Bₗ i)
    ‖periodicHigherContinuousTrace hT s u‖^2 ≤ Cₜ * ‖f‖^2 ∧
      ‖u.val.1‖^2 ≤ Cᵤ * ‖f‖^2 ∧
      ‖u.val.1‖ + ‖periodicHigherContinuousTrace hT s u‖ + ‖u.val.2‖ ≤
        (1 + (1 + Kₗ) * Real.sqrt Cᵤ + Real.sqrt Cₜ) * ‖f‖ := by
  intro d hρ ha₀ hm₀ hη₀ hP hJ₀ ha hη hm hπ hJ hM₀ hM B hB W τ P₀ hW hτ hP₀
    hw hwx hwy dw cdw hwd hτd u hzero f k g₀ K L S Cₜ Cᵤ Kₗ
  let pull (t : ℝ) := (p, Analysis.clampTimeInterval hT t)
  let hx (t : ℝ) : (d t).Lx = 1 := hx₀ (pull t)
  let hy (t : ℝ) : (d t).Ly = 1 := hy₀ (pull t)
  have cpull : Continuous pull := continuous_const.prodMk (Analysis.clampTimeInterval hT).continuous
  have hd : TangentPrimitiveContinuity d := (hd₀.toFirst (by omega)).pullback pull cpull
  have hf : ∀ᵐ t ∂timeMeasure T,
      f t = tangentHigherPhysicalSpatialOperator s (d t) (hx t) (hy t) (u.val.1 t) + u.val.2 t := by
    filter_upwards [tangentHigherPhysicalParabolicOperator_coe hT s d₀ hx₀ hy₀ hd₀ p u] with t ht
    simpa only [tangentHigherPhysicalTimePath_apply] using ht
  let Rₖ := tangentPhysicalFluxRemainderBudget k B
  let cₖ := tangentAppendixSourceFactor k
  let R : H (s+2) →L[ℝ] H (s+1) := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hc : ((0,0) : ℝ × ℝ) ∈ Cell :=
    ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩
  have hP₀' : 0 ≤ P₀ :=
    ((norm_nonneg _).trans (norm_periodicPhysicalPrincipalFlux_le (d 0))).trans (hP₀ 0 h0)
  have hM' : 0 ≤ M₀ * M :=
    mul_nonneg ((abs_nonneg _).trans (hM₀ 0 h0 _ hc)) ((abs_nonneg _).trans (hM 0 h0 _ hc))
  have hR : 0 ≤ Rₖ :=
    tangentPhysicalFluxRemainderBudget_nonneg_of_jet_bound (d 0) (hx 0) (hy 0) k B (hB 0 h0)
  have hcₖ : 0 ≤ cₖ := Real.sqrt_nonneg _
  have gpos : 0 < g₀ := by
    change 0 < (1 - ρmax) / (2 * P) * min (a₀ * m₀ / J₀) (η₀ ^ 2)
    exact mul_pos (div_pos (sub_pos.mpr hρmax) (by positivity))
      (lt_min (div_pos (mul_pos ha₀ hm₀) hJ₀) (by positivity))
  have hK : 0 ≤ K := by
    change 0 ≤ 2 * (1+W) * (1+P₀+Rₖ+cₖ) + M₀*M + τ + 1
    positivity
  have hIoo : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := by
    change ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hbal : ∀ᵐ t ∂timeMeasure T,
      let A := tangentAppendixClosedStateNorm k (R (u.val.1 t))
      let D := tangentAppendixClosedGradientNorm k (u.val.1 t)
      tangentAppendixClosedEnergyRate (d t) (hx t) (hy t) s (dw t) (u.val.1 t) (f t) / 2 +
        g₀ * D^2 ≤ K * (A^2 + A * D + (A+D) * ‖f t‖) := by
    filter_upwards [hIoo, hzero] with t ht hz
    intro A D
    have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hdw : ∀ᵐ z ∂rectangleMeasure 1 1, dw t z ≤ τ := ae_of_all _ fun z =>
      (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using (dw t).norm_coe_le_norm z :
        |dw t z| ≤ ‖dw t‖).trans (hτd t ht))
    have h := tangent_appendix_closed_energyRate_le (d t) (hx t) (hy t)
      ρmax a₀ m₀ η₀ P J₀ M₀ M hρmax (hρ t ht') ha₀ hm₀ hη₀ hP hJ₀
      (ha t ht') (hη t ht') (hm t ht') (hπ t ht') (hJ t ht') (hM₀ t ht') (hM t ht')
      s (u.val.1 t) (f t) hz B (hB t ht') W τ hW hτ (hw t ht') (hwx t ht') (hwy t ht') (dw t) hdw
    have hh : tangentAppendixClosedEnergyRate (d t) (hx t) (hy t) s (dw t) (u.val.1 t) (f t) / 2 +
        g₀ * D^2 ≤ tangentAppendixEnergyCoefficient W (periodicPhysicalPrincipalFluxBound (d t))
          Rₖ cₖ (M₀*M) τ * (A^2 + A*D + (A+D)*‖f t‖) := h.2
    have hKmono : tangentAppendixEnergyCoefficient W (periodicPhysicalPrincipalFluxBound (d t))
        Rₖ cₖ (M₀*M) τ ≤ K := by
      change 2 * (1+W) * (1 + periodicPhysicalPrincipalFluxBound (d t) + Rₖ + cₖ) + M₀*M + τ + 1 ≤
        2 * (1+W) * (1 + P₀ + Rₖ + cₖ) + M₀*M + τ + 1
      gcongr
      exact hP₀ t ht'
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    have hD0 : 0 ≤ D := Real.sqrt_nonneg _
    exact hh.trans (mul_le_mul_of_nonneg_right hKmono (by positivity))
  have henergy := tangentAppendixClosedGraph_energy_bounds_of_rateBudget hT hK gpos hP s
    d hx hy hd hπ dw cdw hwd τ hτd u f hf hbal
  have hL : 0 ≤ L := by
    change 0 ≤ 4 * (K + K^2 / g₀ + 1)
    positivity
  have hS : 0 ≤ S := mul_nonneg hL (Real.exp_nonneg _)
  have hCₜ : 0 ≤ Cₜ := mul_nonneg hP.le hS
  have hCᵤ : 0 ≤ Cᵤ := by
    change 0 ≤ T * P * S + L * (1 + T * P * S) / g₀
    positivity
  have hsq := tangentAppendixClosedGraph_squared_bounds_of_energy hT s u
    (mul_nonneg hCₜ (sq_nonneg ‖f‖)) henergy.1 henergy.2
  exact ⟨hsq.1, hsq.2, tangentAppendix_strong_sum_of_squared_estimates
    hT s d₀ hx₀ hy₀ hd₀ p Bₗ hBₗ hjets u Cᵤ Cₜ hCᵤ hCₜ hsq.2 hsq.1⟩

end DufetelleMath.MathematicalFinance
