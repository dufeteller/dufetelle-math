/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarIntervalExitAnchor
import LSV.StrongExistence.ScalarStoppedItoData

/-! Bounded Itô data at the first positive-factor localization exit. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace LSV

/-- Translate a continuous path by the constant shift that fixes its localized entrance. -/
noncomputable def scalarIntervalAnchoredPath {T : ℝ} (hT : 0 ≤ T) (l r a : ℝ)
    (X : C(Icc (0 : ℝ) T,ℝ)) : C(Icc (0 : ℝ) T,ℝ) :=
  ⟨fun t => X t + scalarIntervalAnchorShift l r a (X ⟨0,le_rfl,hT⟩),
    X.continuous.add continuous_const⟩

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} [Fact (0 ≤ d.T)]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}

local notation "Θ" => Icc (0 : ℝ) d.T
local notation "ν" => μ.prod (volume.restrict (Ioc 0 d.T))
local notation "t₀" => (⟨0,le_rfl,hT.le⟩ : Θ)

/-- The genuine local Brownian factor equation supplies bounded stopped data
on each compact interval. Immediate exits are translated to the same anchor. -/
theorem OriginalLSVCoefficientValues.exists_anchored_intervalExit_ito_data
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (W : Θ → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ ξ, Continuous (W · ξ))
    (X J : Ω → C(Θ,ℝ)) (hXa : StronglyAdapted ℱ (fun t ξ => X ξ t))
    (σ b : ℝ × ℝ → ℝ) (hb : Measurable b)
    (hσp : IsStronglyProgressive ℱ (fun t ξ => σ (t.val,X ξ t)))
    (hX : ∀ᵐ ξ ∂μ, ∀ t, X ξ t = X ξ t₀ + J ξ t +
      ∫ r in Ioc 0 t.val, b (r,X ξ (scalarTimeClamp d.T hT.le r)))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ξ => σ (t.val,X ξ t))) J)
    {l r a A B : ℝ} (ha : a ∈ Icc l r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hLoc : ∀ t ∈ Ioc 0 d.T, ∀ y ∈ Icc l r, |σ (t,y)| ≤ A ∧ |b (t,y)| ≤ B) :
    let τ (ξ : Ω) := scalarIntervalExit hT.le l r (X ξ)
    let Z (ξ : Ω) := scalarIntervalAnchoredPath hT.le l r a (X ξ)
    let R := |l|+|r|
    ∃ P : BoundedScalarItoData μ ℱ (2*R+B*d.T) B,
      P.state = (fun t ξ => Z ξ (min t (τ ξ))) ∧ Measurable τ ∧ Measurable Z ∧
      (∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (τ w.1).val →
        let x := Z w.1 (scalarTimeClamp d.T hT.le w.2)
        x ∈ Icc l r ∧ |σ (w.2,x)| ≤ A ∧ |b (w.2,x)| ≤ B) ∧
      (∀ᵐ w : Ω × ℝ ∂ν,
        P.diff w.2 w.1 = d.stoppedBracketDensity
            (fun t ξ => σ (t,Z ξ (scalarTimeClamp d.T hT.le t))) τ w.2 w.1 ∧
        P.drift w.2 w.1 = d.stoppedBracketDensity
            (fun t ξ => b (t,Z ξ (scalarTimeClamp d.T hT.le t))) τ w.2 w.1) := by
  intro τ Z R
  let k (ξ : Ω) := scalarIntervalAnchorShift l r a (X ξ t₀)
  let B₀ (s : ℝ) (ξ : Ω) := b (s,X ξ (scalarTimeClamp d.T hT.le s))
  let diffusion (t : Θ) (ξ : Ω) := σ (t.val,X ξ t)
  have hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop Θ)) :=
    scalarIntervalExit_isStoppingTime ℱ X hXa l r
  have hτm := d.finite_stoppingTime_measurable ℱ τ hτ
  have hk : StronglyMeasurable[ℱ t₀] k :=
    ((scalarIntervalAnchorShift_measurable l r a).comp (hXa t₀).measurable).stronglyMeasurable
  have hZa : StronglyAdapted ℱ (fun t ξ => Z ξ t) := fun t =>
    (hXa t).add (hk.mono (ℱ.mono t.prop.1))
  have hZm : Measurable Z := ContinuousMap.measurable_iff_eval.2 fun t =>
    ((hZa t).mono (ℱ.le t)).measurable
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 fun t =>
    ((hXa t).mono (ℱ.le t)).measurable
  have hB₀ : Measurable (fun z : ℝ × Ω => B₀ z.1 z.2) :=
    hb.comp (measurable_fst.prodMk (continuous_eval.measurable.comp
      ((hXm.comp measurable_snd).prodMk ((scalarTimeClamp d.T hT.le).continuous.measurable.comp measurable_fst))))
  have hPath (ξ : Ω) : (0 < (τ ξ).val → k ξ = 0) ∧
      ∀ t : Θ, Z ξ (min t (τ ξ)) ∈ Icc l r :=
    let h := scalarIntervalExit_anchor_path hT.le ha (X ξ)
    ⟨h.1,h.2.1⟩
  have hR : 0 ≤ R := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hState : ∀ᵐ ξ ∂μ, ∀ t : Θ, |Z ξ (min t (τ ξ))| ≤ R := ae_of_all _ fun ξ t => by
    obtain ⟨hl,hr⟩ := (hPath ξ).2 t
    exact abs_le.mpr ⟨by dsimp only [R]; linarith only [hl,neg_abs_le l,abs_nonneg r],
      by dsimp only [R]; linarith only [hr,le_abs_self r,abs_nonneg l]⟩
  have hTime : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ∈ Ioc 0 d.T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hBefore : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (τ w.1).val →
      let t := scalarTimeClamp d.T hT.le w.2
      t.val = w.2 ∧ Z w.1 t = X w.1 t ∧ Z w.1 t ∈ Icc l r := by
    filter_upwards [hTime] with w hw ht
    let t := scalarTimeClamp d.T hT.le w.2
    have hTimeEq : t.val = w.2 := scalarTimeClamp_value d.T hT.le w.2 (Ioc_subset_Icc_self hw)
    have hLe : t ≤ τ w.1 := by change t.val ≤ _; rwa [hTimeEq]
    have hShift := (hPath w.1).1 (hw.1.trans_le ht)
    have hValue : Z w.1 t = X w.1 t := by
      change X w.1 t + k w.1 = X w.1 t
      rw [hShift,add_zero]
    have hRange := (hPath w.1).2 t
    rw [min_eq_left hLe] at hRange
    exact ⟨hTimeEq,hValue,hRange⟩
  have hZEq : ∀ᵐ ξ ∂μ, ∀ t, Z ξ t = Z ξ t₀ + J ξ t + ∫ s in Ioc 0 t.val, B₀ s ξ := by
    filter_upwards [hX] with ξ hξ t
    change X ξ t+k ξ = X ξ t₀+k ξ+J ξ t+∫ s in Ioc 0 t.val, B₀ s ξ
    rw [hξ t]
    ring
  have hAB : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (τ w.1).val →
      |B₀ w.2 w.1| ≤ B ∧ |d.progressiveRealExtension hT.le diffusion w.2 w.1| ≤ A := by
    filter_upwards [hTime,hBefore] with w hw hBefore' h
    obtain ⟨ht,hz,hzLoc⟩ := hBefore' h
    let t := scalarTimeClamp d.T hT.le w.2
    have hComp := hLoc w.2 hw (Z w.1 t) hzLoc
    rw [hz] at hComp
    refine ⟨hComp.2,?_⟩
    change |σ (t.val,X w.1 t)| ≤ A
    rw [ht]
    exact hComp.1
  obtain ⟨P,hP,_,hPB,hPD⟩ := d.exists_scalar_stopped_ito_data (hT := hT) hc W diffusion
    hW hWc hσp Z J hZa B₀ hB₀ hZEq hJ τ hτ R B A hR hB hA hState hAB
  refine ⟨P,hP,hτm,hZm,?_,?_⟩
  · filter_upwards [hTime,hBefore] with w hw hBefore' h
    obtain ⟨_,_,hRange⟩ := hBefore' h
    exact ⟨hRange,hLoc w.2 hw _ hRange⟩
  · rw [hPB,hPD]
    filter_upwards [hBefore] with w hw
    by_cases h : w.2 ≤ (τ w.1).val
    · obtain ⟨ht,hz,_⟩ := hw h
      let t := scalarTimeClamp d.T hT.le w.2
      change t.val = w.2 at ht
      change Z w.1 t = X w.1 t at hz
      simp only [stoppedBracketDensity,indicator_of_mem (show w.2 ∈ Iic (τ w.1).val from h)]
      change σ (t.val,X w.1 t) = σ (w.2,Z w.1 t) ∧ b (w.2,X w.1 t) = b (w.2,Z w.1 t)
      rw [ht,hz]
      exact ⟨rfl,rfl⟩
    · simp only [stoppedBracketDensity,indicator_of_notMem (show w.2 ∉ Iic (τ w.1).val from h),and_self]

end LSV
