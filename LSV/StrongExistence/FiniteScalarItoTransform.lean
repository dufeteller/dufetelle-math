/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarStoppedItoData
import LSV.LocalizedContinuousMartingaleStopping
import LSV.LocalizedItoActualBracket
import LSV.StrongExistence.SmallerStopIntegral
import LSV.StrongExistence.BoundedScalarItoTransform
import LSV.FiniteEnergyItoTransformData

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LSV.OriginalLSVCoefficientValues

/-- A common bounded exhaustion identifies the continuous finite-energy
integral with the martingale term of the scalar Itô transform. -/
theorem finiteEnergy_scalar_transform_eq_of_stops
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ξ => (W t ξ)^2-t.val) ℱ μ) (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (X J N : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hXa : StronglyAdapted ℱ (fun t ξ => X ξ t))
    (hJ : Martingale (fun t ξ => J ξ t) ℱ μ) (hN : Martingale (fun t ξ => N ξ t) ℱ μ)
    (F b : ℝ → Ω → ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (hbm : Measurable (Function.uncurry b))
    (hbi : Integrable (fun w : Ω × ℝ => b w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hJI : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F (fun t ξ => J ξ t))
    (hNI : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (fun r ξ => deriv f (X ξ (scalarTimeClamp d.T hT.le r))*F r ξ) (fun t ξ => N ξ t))
    (hEq : ∀ᵐ ξ ∂μ, ∀ t, X ξ t = X ξ ⟨0,le_rfl,hT.le⟩+J ξ t+∫ r in Ioc 0 t.val,b r ξ)
    (τ : ℕ → Ω → Icc (0 : ℝ) d.T)
    (hτ : ∀ n, IsStoppingTime ℱ (fun ξ => (τ n ξ : WithTop (Icc (0 : ℝ) d.T))))
    (hEnd : ∀ᵐ ξ ∂μ, ∃ n, (τ n ξ).val = d.T)
    (R L A : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) (hL : ∀ n, 0 ≤ L n) (hA : ∀ n, 0 ≤ A n)
    (hBound : ∀ n, ∀ᵐ ξ ∂μ, ∀ t, |X ξ (min t (τ n ξ))| ≤ R n)
    (hDensity : ∀ n, ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      w.2 ≤ (τ n w.1).val → |b w.2 w.1| ≤ L n ∧ |F w.2 w.1| ≤ A n) :
    let g := fun r ξ => deriv f (X ξ (scalarTimeClamp d.T hT.le r))*b r ξ +
      deriv (deriv f) (X ξ (scalarTimeClamp d.T hT.le r))/2*(F r ξ)^2
    ∀ᵐ ξ ∂μ, ∀ t, f (X ξ t) = f (X ξ ⟨0,le_rfl,hT.le⟩)+N ξ t+∫ r in Ioc 0 t.val,g r ξ := by
  intro g
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let tT : Icc (0 : ℝ) d.T := ⟨d.T,hT.le,le_rfl⟩
  let U := fun r ξ => deriv f (X ξ (scalarTimeClamp d.T hT.le r))*F r ξ
  let ν := μ.prod (volume.restrict (Ioc (0 : ℝ) d.T))
  have hF₂ : Integrable (fun z : Ω × ℝ => (F z.2 z.1)^2) ν := hJI.integrand_memLp.integrable_sq
  have hU₂ : Integrable (fun z : Ω × ℝ => (U z.2 z.1)^2) ν := hNI.integrand_memLp.integrable_sq
  have hFU : Integrable (fun z : Ω × ℝ => F z.2 z.1*U z.2 z.1) ν :=
    hJI.integrand_memLp.integrable_mul hNI.integrand_memLp
  obtain ⟨_,hJJ,_⟩ := hJI.actual_square_compensator (hT := hT) hJ.stronglyAdapted hW hWsq hW₂
  obtain ⟨_,hNN,_⟩ := hNI.actual_square_compensator (hT := hT) hN.stronglyAdapted hW hWsq hW₂
  obtain ⟨_,hJN⟩ := hJI.actual_cross_compensator (hT := hT) hNI
    hJ.stronglyAdapted hN.stronglyAdapted hW hWsq hW₂
  rw [hc] at hJJ hNN hJN
  have hN₀ := hNI.ae_eq_zero_initial (hT := hT) hW hWsq hW₂
  have hgi : ∀ᵐ ξ ∂μ, IntegrableOn (g · ξ) (Ioc 0 d.T) := by
    filter_upwards [hbi.prod_right_ae,hF₂.prod_right_ae] with ξ hb hf₂
    have hx : Continuous (fun r => X ξ (scalarTimeClamp d.T hT.le r)) :=
      (X ξ).continuous.comp (scalarTimeClamp _ _).continuous
    have hf₁ : ContDiff ℝ 2 (deriv f) :=
      ContDiff.deriv' (n := 2) (show ContDiff ℝ (2+1) f from hf)
    have hg₁ := hf₁.continuous.comp hx
    have hg₂ := ((hf₁.continuous_deriv (by norm_num)).div_const 2).comp hx
    have hi (g : ℝ → ℝ) (hg : Continuous g) (q : ℝ → ℝ)
        (hq : IntegrableOn q (Ioc (0 : ℝ) d.T)) : IntegrableOn (fun s => g s*q s) (Ioc 0 d.T) := by
      obtain ⟨C,hC⟩ := (isCompact_Icc.image hg).isBounded.exists_norm_le
      exact hq.bdd_mul hg.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun r hr =>
          hC _ ⟨r,⟨hr.1.le,hr.2⟩,rfl⟩)))
    exact (hi _ hg₁ _ hb).add (hi _ hg₂ _ hf₂)
  have hGc : ∀ᵐ ξ ∂μ, Continuous (fun t : Icc (0 : ℝ) d.T => ∫ r in Ioc 0 t.val,g r ξ) := by
    filter_upwards [hgi] with ξ hi
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hi
    have hs : ContinuousOn (fun t => ∫ r in (0 : ℝ)..t,g r ξ) (Icc 0 d.T) := by
      simpa only [uIcc_of_le hT.le] using
        intervalIntegral.continuousOn_primitive_interval' h (a := 0) left_mem_uIcc
    convert hs.comp_continuous continuous_subtype_val (fun t => t.2) using 1
    funext t
    exact (intervalIntegral.integral_of_le t.2.1).symm
  have hLocal (n : ℕ) : ∀ᵐ ξ ∂μ, ∀ t,
      f (X ξ (min t (τ n ξ))) = f (X ξ t₀)+N ξ (min t (τ n ξ))+
        ∫ r in Ioc 0 (min t (τ n ξ)).val, g r ξ := by
    let σ := τ n
    let B := d.stoppedBracketDensity b σ
    let D := d.stoppedBracketDensity F σ
    let M := fun t ξ => J ξ (min t (σ ξ))
    let P := fun t ξ => N ξ (min t (σ ξ))
    let Y := fun t ξ => X ξ (min t (σ ξ))
    have hM := d.continuous_martingale_stopped hT μ ℱ (fun t ξ => J ξ t) hJ
      (fun ξ => (J ξ).continuous) σ (hτ n)
    have hP := d.continuous_martingale_stopped hT μ ℱ (fun t ξ => N ξ t) hN
      (fun ξ => (N ξ).continuous) σ (hτ n)
    have hMc (ξ : Ω) : Continuous (M · ξ) := (J ξ).continuous.comp (continuous_id.min continuous_const)
    have hPc (ξ : Ω) : Continuous (P · ξ) := (N ξ).continuous.comp (continuous_id.min continuous_const)
    have hP₂ (t : Icc (0 : ℝ) d.T) : MemLp (P t) 2 μ := by
      have hStop := (isStoppingTime_const ℱ t).min (hτ n)
      have hh : IsStoppingTime ℱ (fun ξ => ((min t (σ ξ)) : WithTop (Icc (0 : ℝ) d.T))) := by
        simpa only [WithTop.coe_min] using hStop
      have h := d.continuous_martingale_stopped_condExp hT μ ℱ (fun t ξ => N ξ t) hN
        (fun ξ => (N ξ).continuous) (fun ξ => min t (σ ξ)) hh
      have hInt : MemLp (μ[(fun ξ => N ξ tT) | hh.measurableSpace]) 2 μ :=
        MemLp.condExp (by norm_num) (hNI.integral_memLp tT)
      exact (memLp_congr_ae h).mpr hInt
    have hStopCov {I K : Ω → C(Icc (0 : ℝ) d.T, ℝ)} (hI : Martingale (fun t ξ => I ξ t) ℱ μ)
        (hK : Martingale (fun t ξ => K ξ t) ℱ μ) {c : ℝ → Ω → ℝ}
        (hcm : Measurable (Function.uncurry c))
        (hci : Integrable (fun w : Ω × ℝ => c w.2 w.1) ν)
        (hq : Martingale (fun t ξ => I ξ t*K ξ t-∫ r in Ioc 0 t.val,c r ξ) ℱ μ) :
        Martingale (fun t ξ => I ξ (min t (σ ξ))*K ξ (min t (σ ξ))-
          ∫ r in Ioc 0 t.val,d.stoppedBracketDensity c σ r ξ) ℱ μ := by
      apply d.continuous_cross_compensator_smaller_stop hT μ ℱ hc _ _ c hI.stronglyAdapted
        hK.stronglyAdapted (fun ξ => (I ξ).continuous) (fun ξ => (K ξ).continuous)
        hcm hci.prod_right_ae (fun _ => tT) σ (hτ n) (fun ξ => (σ ξ).2.2)
      convert hq using 1
      funext t ξ
      have htop : t ≤ tT := t.2.2
      simp only [min_eq_left htop,bracketDensityPrimitive]
    have hFstop (r : ℝ) (ξ : Ω) :
        d.stoppedBracketDensity (fun s η => (F s η)^2) σ r ξ = (D r ξ)^2 := by
      by_cases hr : r ∈ Iic (σ ξ).val <;> simp [D,stoppedBracketDensity,hr]
    have hM₂ : Martingale (fun t ξ => (M t ξ)^2-∫ r in Ioc 0 t.val,(D r ξ)^2) ℱ μ := by
      have hh := hStopCov hJ hJ (c := fun r ξ => (F r ξ)^2) (hJI.integrand_measurable.pow_const 2)
        hF₂ (by simpa only [pow_two] using hJJ)
      simp only [hFstop] at hh
      simpa only [M,pow_two] using hh
    have hσm := d.finite_stoppingTime_measurable ℱ σ (hτ n)
    have hDm := (d.stoppedBracketDensity_measurable F hJI.integrand_measurable σ hσm).comp measurable_swap
    have hBm := (d.stoppedBracketDensity_measurable b hbm σ hσm).comp measurable_swap
    have hS : ∀ᵐ ξ ∂μ, ∀ t, Y t ξ = X ξ t₀+M t ξ+∫ r in Ioc 0 t.val,B r ξ := by
      filter_upwards [hEq] with ξ he t
      change Y t ξ = X ξ t₀+M t ξ+d.bracketDensityPrimitive B t ξ
      rw [d.stoppedBracketDensity_primitive]
      exact he _
    have hBD : ∀ᵐ w : Ω × ℝ ∂ν, |B w.2 w.1| ≤ L n ∧ |D w.2 w.1| ≤ A n := by
      filter_upwards [hDensity n] with w hw
      by_cases hb : w.2 ∈ Iic (σ w.1).val
      · simpa only [B,D,stoppedBracketDensity,indicator_of_mem hb] using hw hb
      · simp only [B,D,stoppedBracketDensity,indicator_of_notMem hb,abs_zero]
        exact ⟨hL n,hA n⟩
    obtain ⟨Q,hQY,hQM,hQB,hQD⟩ := exists_stopped_expected_ito_data (hT := hT) X hXa σ (hτ n)
      M hM (ae_of_all _ hMc) B D hBm hDm hM₂ hS (R n) (L n) (A n) (hR n) (hL n) (hBound n) hBD
    have hBefore (r : ℝ) (ξ : Ω) (hr : r ∈ Ioc (0 : ℝ) d.T) (hle : r ≤ (σ ξ).val) :
        Y (scalarTimeClamp d.T hT.le r) ξ = X ξ (scalarTimeClamp d.T hT.le r) := by
      have h : scalarTimeClamp d.T hT.le r ≤ σ ξ := by
        change (scalarTimeClamp d.T hT.le r).val ≤ _
        rwa [scalarTimeClamp_value d.T hT.le r ⟨hr.1.le,hr.2⟩]
      simp only [Y,min_eq_left h]
    have hUstop (t : Icc (0 : ℝ) d.T) (ξ : Ω) :
        (∫ r in Ioc 0 t.val,d.stoppedBracketDensity (fun s η => (U s η)^2) σ r ξ) =
          ∫ r in Ioc 0 t.val,(deriv f (Y (scalarTimeClamp d.T hT.le r) ξ))^2*(D r ξ)^2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
      by_cases hb : r ∈ Iic (σ ξ).val
      · simp [D,U,stoppedBracketDensity,hb,hBefore _ _ ⟨hr.1,hr.2.trans t.2.2⟩ hb,mul_pow]
      · simp [D,stoppedBracketDensity,hb]
    have hCrossStop (t : Icc (0 : ℝ) d.T) (ξ : Ω) :
        (∫ r in Ioc 0 t.val,d.stoppedBracketDensity (fun s η => F s η*U s η) σ r ξ) =
          ∫ r in Ioc 0 t.val,deriv f (Y (scalarTimeClamp d.T hT.le r) ξ)*(D r ξ)^2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
      by_cases hb : r ∈ Iic (σ ξ).val
      · simp [D,U,stoppedBracketDensity,hb,hBefore _ _ ⟨hr.1,hr.2.trans t.2.2⟩ hb]
        ring
      · simp [D,stoppedBracketDensity,hb]
    have hPNa : Martingale (fun t ξ => (P t ξ)^2-
      ∫ r in Ioc 0 t.val,(deriv f (Q.state (scalarTimeClamp d.T hT.le r) ξ))^2*(Q.diff r ξ)^2) ℱ μ := by
      have hh := hStopCov hN hN (c := fun r ξ => (U r ξ)^2)
        (hNI.integrand_measurable.pow_const 2) hU₂ (by simpa only [pow_two] using hNN)
      simp only [hUstop] at hh
      simpa only [P,hQY,hQD,pow_two] using hh
    have hPQ : Martingale (fun t ξ => Q.mart t ξ*P t ξ-
      ∫ r in Ioc 0 t.val,deriv f (Q.state (scalarTimeClamp d.T hT.le r) ξ)*(Q.diff r ξ)^2) ℱ μ := by
      simpa only [hQM,P,M,hQY,hQD,hCrossStop] using hStopCov hJ hN
        (c := fun r ξ => F r ξ*U r ξ) (hJI.integrand_measurable.mul hNI.integrand_measurable) hFU hJN
    have hDClock := timeLaw_energy_primitive_continuous_monotone μ d.T hT.le Q.diff Q.square_diff
    have hAB : ∀ᵐ ξ ∂μ, ∀ t : Icc (0 : ℝ) d.T,
        |∫ r in Ioc 0 t.val,(Q.diff r ξ)^2| ≤ (A n)^2*d.T := by
      filter_upwards [Measure.ae_ae_of_ae_prod hBD,Q.square_diff.integrable_sq.prod_right_ae] with ξ hb hi t
      rw [abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
      have hSub : Ioc (0 : ℝ) t.val ⊆ Ioc 0 d.T := Ioc_subset_Ioc le_rfl t.2.2
      calc
        _ ≤ ∫ _ in Ioc (0 : ℝ) t.val,(A n)^2 := integral_mono_ae
          (hi.mono_measure (Measure.restrict_mono hSub le_rfl)) (integrable_const _)
          ((hb.filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl))).mono
            (fun r h => by
              change (Q.diff r ξ)^2 ≤ (A n)^2
              rw [hQD,← sq_abs (D r ξ)]
              exact pow_le_pow_left₀ (abs_nonneg _) h.2 _))
        _ = t.val*(A n)^2 := by simp [MeasureTheory.measureReal_def,Real.volume_Ioc,t.2.1]
        _ ≤ _ := by rw [mul_comm ((A n)^2) d.T]; gcongr; exact t.2.2
    have hApply (t : Icc (0 : ℝ) d.T) := Q.transform_eq_of_compensators hT.le μ ℱ
      (add_nonneg (mul_nonneg (by norm_num) (hR n)) (mul_nonneg (hL n) hT.le))
      (hL n) f hf P hP hP₂ hPNa hPQ ((A n)^2*d.T) (by positivity)
      ((hDClock.and hAB).mono (fun ξ h => ⟨h.1.1,h.1.2,h.2⟩)) t₀ t t.2.1
    have hAt (t : Icc (0 : ℝ) d.T) : ∀ᵐ ξ ∂μ,
        f (Y t ξ) = f (X ξ t₀)+P t ξ+∫ r in Ioc 0 (min t (σ ξ)).val,g r ξ := by
      filter_upwards [hApply t,hN₀] with ξ h h₀
      have hb (r : ℝ) (hr : r ∈ Ioc 0 d.T) :
          deriv f (Y (scalarTimeClamp d.T hT.le r) ξ)*B r ξ+
            deriv (deriv f) (Y (scalarTimeClamp d.T hT.le r) ξ)/2*(D r ξ)^2 =
          d.stoppedBracketDensity g σ r ξ := by
        by_cases hh : r ∈ Iic (σ ξ).val
        · simp [B,D,g,stoppedBracketDensity,hh,hBefore _ _ hr hh]
        · simp [B,D,stoppedBracketDensity,hh]
      have hInt : (∫ r in Ioc (0 : ℝ) t.val,
          deriv f (Y (scalarTimeClamp d.T hT.le r) ξ)*B r ξ+
            deriv (deriv f) (Y (scalarTimeClamp d.T hT.le r) ξ)/2*(D r ξ)^2) =
          ∫ r in Ioc 0 (min t (σ ξ)).val,g r ξ := by
        calc
          _ = ∫ r in Ioc (0 : ℝ) t.val,d.stoppedBracketDensity g σ r ξ := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
            exact hb r ⟨hr.1,hr.2.trans t.2.2⟩
          _ = _ := d.stoppedBracketDensity_primitive g σ t ξ
      have hmin : min t₀ (σ ξ) = t₀ := min_eq_left (σ ξ).2.1
      rw [hQY,hQB,hQD] at h
      change f (Y t ξ)-f (Y t₀ ξ) = P t ξ-P t₀ ξ+
        ∫ r in Ioc 0 t.val,deriv f (Y (scalarTimeClamp d.T hT.le r) ξ)*B r ξ+
          deriv (deriv f) (Y (scalarTimeClamp d.T hT.le r) ξ)/2*(D r ξ)^2 at h
      have hY₀ : Y t₀ ξ = X ξ t₀ := by simp only [Y,hmin]
      have hP₀ : P t₀ ξ = 0 := by simpa only [P,hmin] using h₀
      rw [hY₀,hP₀,sub_zero,hInt] at h
      linarith only [h]
    let lhs := fun ξ t => f (Y t ξ)
    let rhs := fun ξ t => f (X ξ t₀)+P t ξ+∫ r in Ioc 0 (min t (σ ξ)).val,g r ξ
    let grid := d.scalarNormalizationGrid hT.le
    have hGrid : ∀ᵐ ξ ∂μ, ∀ n k, lhs ξ (grid n k) = rhs ξ (grid n k) :=
      ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun k => hAt (grid n k)))
    filter_upwards [hGc,hGrid] with ξ h hGrid t
    obtain ⟨k,_,hKt⟩ := d.scalarNormalizationGrid_approximates hT t
    have hLeft : Continuous (lhs ξ) :=
      hf.continuous.comp ((X ξ).continuous.comp (continuous_id.min continuous_const))
    have hRight : Continuous (rhs ξ) :=
      (continuous_const.add (hPc ξ)).add (h.comp (continuous_id.min continuous_const))
    have hSame : (fun n => lhs ξ (grid n (k n))) = fun n => rhs ξ (grid n (k n)) :=
      funext (fun n => hGrid n (k n))
    have hLim : Tendsto (fun n => lhs ξ (grid n (k n))) atTop (𝓝 (lhs ξ t)) :=
      hLeft.continuousAt.tendsto.comp hKt
    rw [hSame] at hLim
    exact tendsto_nhds_unique hLim (hRight.continuousAt.tendsto.comp hKt)
  filter_upwards [hEnd,ae_all_iff.mpr hLocal] with ξ hEnd hs t
  obtain ⟨n,hn⟩ := hEnd
  have hm : t ≤ τ n ξ := by change t.val ≤ _; rw [hn]; exact t.2.2
  simpa only [min_eq_left hm] using hs n t

end LSV.OriginalLSVCoefficientValues
