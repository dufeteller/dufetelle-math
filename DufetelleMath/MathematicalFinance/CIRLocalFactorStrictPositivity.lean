/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarIntervalExitItoData
import DufetelleMath.MathematicalFinance.CIRIntervalExhaustion
import DufetelleMath.MathematicalFinance.PerturbedCIRStoppedInversePower

/-! Strict positivity of a continuous local Brownian factor under a Feller margin. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open LSV

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} [Fact (0 ≤ d.T)]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}

local notation "Θ" => Icc (0 : ℝ) d.T
local notation "ν" => μ.prod (volume.restrict (Ioc 0 d.T))
local notation "t₀" => (⟨0,le_rfl,hT.le⟩ : Θ)
local notation "t₁" => (⟨d.T,hT.le,le_rfl⟩ : Θ)

/-- A positive entrance with a finite admissible inverse moment keeps the
continuous local factor strictly positive through the whole horizon. -/
theorem cirLocalFactor_ae_strictlyPositive
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (W : Θ → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ ξ, Continuous (W · ξ))
    (X J : Ω → C(Θ,ℝ)) (hXa : StronglyAdapted ℱ (fun t ξ => X ξ t))
    (σ b : ℝ × ℝ → ℝ) (hσ : Measurable σ) (hb : Measurable b)
    (hσp : IsStronglyProgressive ℱ (fun t ξ => σ (t.val,X ξ t)))
    (hX : ∀ᵐ ξ ∂μ, ∀ t, X ξ t = X ξ t₀ + J ξ t +
      ∫ r in Ioc 0 t.val, b (r,X ξ (scalarTimeClamp d.T hT.le r)))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ξ => σ (t.val,X ξ t))) J)
    {A B v p : ℝ} (hB : 0 ≤ B) (hp : 0 < p) (hF : (p+1)*v ≤ 2*A)
    (hCoef : ∀ t ∈ Ioc 0 d.T, ∀ y > 0, A-B*y ≤ b (t,y) ∧ σ (t,y)^2 ≤ v*y)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (ha : ∀ n, (1 : ℝ) ∈ Icc (ε n) (L n))
    (D E : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n) (hE : ∀ n, 0 ≤ E n)
    (hLoc : ∀ n t, t ∈ Ioc 0 d.T → ∀ y ∈ Icc (ε n) (L n), |σ (t,y)| ≤ D n ∧ |b (t,y)| ≤ E n)
    (hInit : ∀ᵐ ξ ∂μ, 0 < X ξ t₀)
    (hInitMoment : Integrable (fun ξ => (X ξ t₀)^(-p)) μ) :
    ∀ᵐ ξ ∂μ, ∀ t : Θ, 0 < X ξ t := by
  let τ (n : ℕ) (ξ : Ω) := scalarIntervalExit hT.le (ε n) (L n) (X ξ)
  let Z (n : ℕ) (ξ : Ω) := scalarIntervalAnchoredPath hT.le (ε n) (L n) 1 (X ξ)
  let C₀ := (∫ ξ, ((X ξ t₀)^(-p)+1) ∂μ)
  let C := Real.exp (p*B*d.T)*C₀
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 fun t =>
    ((hXa t).mono (ℱ.le t)).measurable
  have hData (n : ℕ) := d.exists_anchored_intervalExit_ito_data (hT := hT) hc W hW hWc X J hXa
    σ b hb hσp hX hJ (ha n) (hD n) (hE n) (hLoc n)
  have hτ (n : ℕ) : Measurable (τ n) := (hData n).choose_spec.2.1
  have hZ (n : ℕ) : Measurable (Z n) := (hData n).choose_spec.2.2.1
  have hPath (n : ℕ) (ξ : Ω) (t : Θ) : Z n ξ (min t (τ n ξ)) ∈ Icc (ε n) (L n) :=
    (scalarIntervalExit_anchor_path hT.le (ha n) (X ξ)).2.1 t
  have hTest (n : ℕ) :
      ∃ φ : ℝ → ℝ, (∀ y ∈ Icc (ε n) (L n), φ y = y^(-p)) ∧ (∀ y, 0 ≤ φ y) ∧
        Measurable (fun ξ => φ (Z n ξ (τ n ξ))) ∧ Integrable (fun ξ => φ (Z n ξ (τ n ξ))) μ ∧
        (∫ ξ, φ (Z n ξ (τ n ξ)) ∂μ) ≤ C := by
    let P := (hData n).choose
    have hDataSpec := (hData n).choose_spec
    let R := |ε n|+|L n|
    have hBefore : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (τ n w.1).val →
        let x := Z n w.1 (scalarTimeClamp d.T hT.le w.2)
        x ∈ Icc (ε n) (L n) ∧ |σ (w.2,x)| ≤ D n ∧ |b (w.2,x)| ≤ E n :=
      hDataSpec.2.2.2.1
    have hTime : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ∈ Ioc 0 d.T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    have hGen : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (τ n w.1).val →
        let x := Z n w.1 (scalarTimeClamp d.T hT.le w.2)
        x ∈ Icc (ε n) (L n) ∧ A-B*x ≤ b (w.2,x) ∧ σ (w.2,x)^2 ≤ v*x := by
      filter_upwards [hBefore,hTime] with w hw ht hwStop
      have hR := (hw hwStop).1
      exact ⟨hR,hCoef w.2 ht _ ((hε n).trans_le hR.1)⟩
    have hZInit (ξ : Ω) : 0 < Z n ξ t₀ := by
      have h := hPath n ξ t₀
      rw [min_eq_left (show t₀ ≤ τ n ξ from (τ n ξ).prop.1)] at h
      exact (hε n).trans_le h.1
    have hMomentDom : ∀ᵐ ξ ∂μ, (Z n ξ t₀)^(-p) ≤ (X ξ t₀)^(-p)+1 := by
      filter_upwards [hInit] with ξ hξ
      have h := (scalarIntervalAnchorShift_moment_le (l := ε n) (r := L n)
        (p := p) (a := 1) zero_le_one hξ.le).2
      change (X ξ t₀ + scalarIntervalAnchorShift (ε n) (L n) 1 (X ξ t₀))^(-p) ≤ (X ξ t₀)^(-p)+1
      simpa only [Real.one_rpow] using h
    have hMeas0 : Measurable (fun ξ => (Z n ξ t₀)^(-p)) :=
      (continuous_eval.measurable.comp ((hZ n).prodMk measurable_const)).pow_const _
    have hZMoment : Integrable (fun ξ => (Z n ξ t₀)^(-p)) μ :=
      (hInitMoment.add (integrable_const 1)).mono' hMeas0.aestronglyMeasurable
        (hMomentDom.mono fun ξ hξ => (Real.norm_of_nonneg (Real.rpow_nonneg (hZInit ξ).le _)).trans_le hξ)
    have hBound : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (τ n w.1).val →
        let x := Z n w.1 (scalarTimeClamp d.T hT.le w.2)
        |σ (w.2,x)| ≤ D n ∧ |b (w.2,x)| ≤ E n :=
      hBefore.mono fun _ hw h => (hw h).2
    obtain ⟨φ,hSmooth,hCompact,hEq,hNonneg,hExp⟩ :=
      cirStoppedInversePower_from_boundedIto (hT := hT) (Z n) (hZ n) (τ n) (hτ n) σ b hσ hb
        (D n) (E n) (hD n) (hE n) hBound (2*R+E n*d.T) (E n) (add_nonneg (mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (abs_nonneg _))) (mul_nonneg (hE n) hT.le))
        (hE n) P hDataSpec.1 hDataSpec.2.2.2.2 (hε n) ((ha n).1.trans (ha n).2)
        hp hB hF hGen (ae_of_all _ hZInit) hZMoment
    have hMeas : Measurable (fun ξ => φ (Z n ξ (τ n ξ))) :=
      hSmooth.continuous.measurable.comp (continuous_eval.measurable.comp ((hZ n).prodMk (hτ n)))
    obtain ⟨M,hM⟩ := hCompact.exists_bound_of_continuous hSmooth.continuous
    have hInt : Integrable (fun ξ => φ (Z n ξ (τ n ξ))) μ :=
      (integrable_const M).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun ξ => hM _)
    have hExp' : Real.exp (-(p*B)*d.T)*(∫ ξ, φ (Z n ξ (τ n ξ)) ∂μ) ≤ C₀ := by
      have h := hExp t₁
      simp only [show ∀ ξ, min t₁ (τ n ξ) = τ n ξ from fun ξ => min_eq_right (τ n ξ).prop.2,
        integral_const_mul] at h
      exact h.trans (integral_mono_ae hZMoment (hInitMoment.add (integrable_const 1)) hMomentDom)
    have hBoundT := mul_le_mul_of_nonneg_left hExp' (Real.exp_nonneg (p*B*d.T))
    rw [← mul_assoc,← Real.exp_add,show p*B*d.T+ -(p*B)*d.T = 0 by ring,Real.exp_zero,one_mul] at hBoundT
    exact ⟨φ,hEq,hNonneg,hMeas,hInt,hBoundT⟩
  let F (n : ℕ) (ξ : Ω) := (hTest n).choose (Z n ξ (τ n ξ))
  let Y (n : ℕ) (ξ : Ω) := X ξ (τ n ξ)
  let bad : Set Ω := {ξ | 0 < X ξ t₀ ∧ ∃ t, X ξ t ≤ 0}
  have hBad : μ bad = 0 := by
    apply cirBoundary_no_lower_exit_of_pathwise_compact_tests μ Y F ε hp hε hε₀
      (fun n => ae_of_all _ fun ξ => (hTest n).choose_spec.2.1 _)
      (fun n => (hTest n).choose_spec.2.2.2.1) (fun n => (hTest n).choose_spec.2.2.2.2)
      (fun n => continuous_eval.measurable.comp (hXm.prodMk (hτ n)))
      (fun n => (hTest n).choose_spec.2.2.1) bad
    intro ξ hξ
    have he := cirEventually_lower_intervalExit_of_hits_nonpositive hT.le (X ξ) hξ.1 ε L hε hε₀ hL hξ.2
    refine he.mono fun n hn => ?_
    have hShift : Z n ξ (τ n ξ) = Y n ξ := by
      change X ξ (τ n ξ)+scalarIntervalAnchorShift (ε n) (L n) 1 (X ξ t₀) = X ξ (τ n ξ)
      simp only [scalarIntervalAnchorShift,ite_eq_left hn.1,add_zero]
    have hY : Y n ξ = ε n := hn.2
    have hy : Y n ξ ∈ Icc (ε n) (L n) := hY.symm ▸ ⟨le_rfl,(ha n).1.trans (ha n).2⟩
    exact ⟨hY.symm ▸ hε n,hY.le,by unfold F; rw [hShift]; exact (hTest n).choose_spec.1 _ hy⟩
  have hNoBad : ∀ᵐ ξ ∂μ, ξ ∉ bad := ae_iff.mpr (by
    simpa only [not_not, Set.ofPred_mem_eq] using hBad)
  filter_upwards [hInit,hNoBad] with ξ hξ hGood t
  exact lt_of_not_ge fun h => hGood ⟨hξ,t,h⟩

end DufetelleMath.MathematicalFinance
