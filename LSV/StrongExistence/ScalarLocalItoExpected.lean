/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarAbsorbingPathUniqueness
import LSV.StrongExistence.ScalarStoppedItoData
import LSV.StrongExistence.ScalarPairCommonStopAE
import LSV.StrongExistence.ScalarIntervalExit

/-! Marginal tests obtained from the factor's actual stochastic integrals. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 5500000

namespace LSV

/-- A stopped diagonal pair gives the test identity for one coordinate. -/
theorem OriginalLSVCoefficientValues.scalar_expected_ito_stop
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (X : Ω → C(Icc (0 : ℝ) d.T,ℝ)) (τ : Ω → Icc (0 : ℝ) d.T)
    (σ b : ℝ × ℝ → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      w.2 ≤ (τ w.1).val →
        |σ (w.2,X w.1 (scalarTimeClamp d.T hT.le w.2))| ≤ A ∧
        |b (w.2,X w.1 (scalarTimeClamp d.T hT.le w.2))| ≤ B)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (P : BoundedScalarItoData μ ℱ R L)
    (hX : P.state = fun t ξ => X ξ (min t (τ ξ)))
    (hFields : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      P.diff w.2 w.1 = d.stoppedBracketDensity
          (fun r ξ => σ (r,X ξ (scalarTimeClamp d.T hT.le r))) τ w.2 w.1 ∧
      P.drift w.2 w.1 = d.stoppedBracketDensity
          (fun r ξ => b (r,X ξ (scalarTimeClamp d.T hT.le r))) τ w.2 w.1)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (t : Icc (0 : ℝ) d.T) :
    HasScalarExpectedStoppedTest hT.le μ X τ φ
      (fun z => σ z^2/2*deriv (deriv φ) z.2+b z*deriv φ z.2) t := by
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have hc : Martingale (fun s ξ => P.mart s ξ*P.mart s ξ -
    ∫ r in Ioc 0 s.val,P.diff r ξ*P.diff r ξ) ℱ μ := by
    simpa only [pow_two] using P.compensator
  have hh := d.scalar_maximum_expected_ito_common_stop_ae (hT := hT) τ
    (fun s ξ => X ξ s) (fun s ξ => X ξ s) σ b A B 0 hA hB le_rfl
    (h.mono (fun w hw hle => by
      obtain ⟨h₁,h₂⟩ := hw hle
      exact ⟨h₁,h₁,h₂,h₂,by simp⟩)) R L hR hL P P hX hX (hFields.mono (fun _ hw => ⟨hw.1,hw.1,hw.2,hw.2⟩)) hc
    t₀ t t.2.1 φ hφ hφc
  dsimp only at hh
  have hmin (ξ : Ω) : min t₀ (τ ξ) = t₀ := min_eq_left (τ ξ).2.1
  simp only [max_self,hmin] at hh
  unfold HasScalarExpectedStoppedTest
  rw [hh]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  dsimp only
  split <;> ring

/-- On a compact interval with absorbing exits, the Brownian factor
equations give local uniqueness under the compact coefficient bounds.
Boundary values of the generator
can be set to zero because the spacetime graph of each exit is null. -/
theorem OriginalLSVCoefficientValues.scalar_factor_ae_eq_until_compact_exits
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ ξ, Continuous (W · ξ))
    (X Y J N : Ω → C(Icc (0 : ℝ) d.T,ℝ))
    (hX : StronglyAdapted ℱ (fun t ξ => X ξ t)) (hY : StronglyAdapted ℱ (fun t ξ => Y ξ t))
    (σ b : ℝ × ℝ → ℝ) (hσ : Measurable σ) (hb : Measurable b)
    (hXσ : IsStronglyProgressive ℱ (fun t ξ => σ (t.val,X ξ t)))
    (hYσ : IsStronglyProgressive ℱ (fun t ξ => σ (t.val,Y ξ t)))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ξ => σ (t.val,X ξ t))) J)
    (hN : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ξ => σ (t.val,Y ξ t))) N)
    (hEX : ∀ᵐ ξ ∂μ, ∀ t, X ξ t = X ξ ⟨0,le_rfl,hT.le⟩ + J ξ t +
      ∫ r in Ioc 0 t.val,b (r,X ξ (scalarTimeClamp d.T hT.le r)))
    (hEY : ∀ᵐ ξ ∂μ, ∀ t, Y ξ t = Y ξ ⟨0,le_rfl,hT.le⟩ + N ξ t +
      ∫ r in Ioc 0 t.val,b (r,Y ξ (scalarTimeClamp d.T hT.le r)))
    (tx ty : Ω → Icc (0 : ℝ) d.T)
    (htx : IsStoppingTime ℱ (fun ξ => (tx ξ : WithTop (Icc (0 : ℝ) d.T))))
    (hty : IsStoppingTime ℱ (fun ξ => (ty ξ : WithTop (Icc (0 : ℝ) d.T))))
    (l r : ℝ) (hlr : l ≤ r)
    (dx dy : Ω → ℝ)
    (hdx : StronglyMeasurable[ℱ ⟨0,le_rfl,hT.le⟩] dx)
    (hdy : StronglyMeasurable[ℱ ⟨0,le_rfl,hT.le⟩] dy)
    (hzero : ∀ᵐ ξ ∂μ, ((tx ξ).val > 0 → dx ξ=0) ∧ ((ty ξ).val > 0 → dy ξ=0))
    (hpath : ∀ᵐ ξ ∂μ,
      (∀ t, X ξ (min t (tx ξ))+dx ξ ∈ Icc l r ∧ Y ξ (min t (ty ξ))+dy ξ ∈ Icc l r) ∧
      ((tx ξ).val < d.T → X ξ (tx ξ)+dx ξ=l ∨ X ξ (tx ξ)+dx ξ=r) ∧
      ((ty ξ).val < d.T → Y ξ (ty ξ)+dy ξ=l ∨ Y ξ (ty ξ)+dy ξ=r))
    (hinterior : ∀ᵐ ξ ∂μ, (∀ t < tx ξ, X ξ t+dx ξ ∈ Ioo l r) ∧
      (∀ t < ty ξ, Y ξ t+dy ξ ∈ Ioo l r))
    (hinit : ∀ᵐ ξ ∂μ, X ξ ⟨0,le_rfl,hT.le⟩ = Y ξ ⟨0,le_rfl,hT.le⟩)
    (hshift : ∀ᵐ ξ ∂μ, dx ξ = dy ξ)
    (A B c K : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hK : 0 ≤ K)
    (Good : Set ℝ) (hGood : MeasurableSet Good)
    (hfull : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T), t ∈ Good)
    (hAG : c ≤ A^2)
    (hAB : ∀ (t x : ℝ), t ∈ Good → x ∈ Icc l r → |σ (t,x)| ≤ A ∧ |b (t,x)| ≤ B)
    (he : ∀ t ∈ Good, ∀ x ∈ Ioo l r, c ≤ σ (t,x)^2)
    (hLip : ∀ t ∈ Good, ∀ x y, x ∈ Icc l r → y ∈ Icc l r →
      |σ (t,x)-σ (t,y)| ≤ K*|x-y|) :
    ∀ᵐ ξ ∂μ, ∀ t, X ξ (min t (min (tx ξ) (ty ξ))) = Y ξ (min t (min (tx ξ) (ty ξ))) := by
  classical
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let translate := fun (P : Ω → C(Icc (0 : ℝ) d.T,ℝ)) (k : Ω → ℝ) (ξ : Ω) =>
    (⟨fun t => P ξ t+k ξ,(P ξ).continuous.add continuous_const⟩ : C(Icc (0 : ℝ) d.T,ℝ))
  have hAdapt (P : Ω → C(Icc (0 : ℝ) d.T,ℝ))
      (hs : StronglyAdapted ℱ (fun t ξ => P ξ t)) (k : Ω → ℝ)
      (hk : StronglyMeasurable[ℱ t₀] k) :
      StronglyAdapted ℱ (fun t ξ => translate P k ξ t) := fun t =>
    (hs t).add (hk.mono (ℱ.mono t.2.1))
  let X' := translate X dx
  let Y' := translate Y dy
  let R := |l|+|r|
  let R' := 2*R+B*d.T
  have hR : 0 ≤ R := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR' : 0 ≤ R' := add_nonneg (mul_nonneg (by norm_num) hR) (mul_nonneg hB hT.le)
  let S := fun z : ℝ × ℝ => σ ((scalarTimeClamp d.T hT.le z.1).val,z.2)
  let sig := fun z : ℝ × ℝ => if z.1 ∈ Good then σ z else Real.sqrt c
  let β := fun z : ℝ × ℝ => if z.1 ∈ Good then b z else 0
  have hsig : Measurable sig := hσ.ite (measurable_fst hGood) measurable_const
  have hβ : Measurable β := hb.ite (measurable_fst hGood) measurable_const
  have hSS (t : ℝ) (ht : t ∈ Icc 0 d.T) (x : ℝ) : S (t,x) = σ (t,x) := by
    dsimp only [S]
    rw [scalarTimeClamp_value d.T hT.le t ht]
  have hComp (t x : ℝ) (hx : x ∈ Icc l r) : |sig (t,x)| ≤ A ∧ |β (t,x)| ≤ B := by
    by_cases ht : t ∈ Good
    · simpa only [sig,β,if_pos ht] using hAB t x ht hx
    · have hsq : Real.sqrt c ≤ A := by
        rw [← Real.sqrt_sq hA]
        exact Real.sqrt_le_sqrt hAG
      simpa only [sig,β,if_neg ht,abs_of_nonneg (Real.sqrt_nonneg c),abs_zero] using ⟨hsq,hB⟩
  let a := fun z : ℝ × ℝ => if z.2 ∈ Ioo l r then sig z^2 else 0
  let v := fun z : ℝ × ℝ => if z.2 ∈ Ioo l r then β z else 0
  have ha : Measurable a := (hsig.pow_const 2).ite (measurable_snd measurableSet_Ioo) measurable_const
  have hv : Measurable v := hβ.ite (measurable_snd measurableSet_Ioo) measurable_const
  have hab (z : ℝ × ℝ) : a z ∈ Icc 0 (A^2) ∧ |v z| ≤ B := by
    by_cases hz : z.2 ∈ Ioo l r
    · obtain ⟨h₁,h₂⟩ := hComp z.1 z.2 (Ioo_subset_Icc_self hz)
      simp only [a,v,if_pos hz]
      exact ⟨⟨sq_nonneg _,by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2⟩,h₂⟩
    · simpa only [a,v,if_neg hz,abs_zero] using And.intro
        (show (0 : ℝ) ∈ Icc 0 (A^2) from ⟨le_rfl,sq_nonneg _⟩) hB
  have he' (t : ℝ) (_ : t ∈ Ioc 0 d.T) (x : ℝ) (hx : x ∈ Ioo l r) : c ≤ a (t,x) := by
    by_cases ht : t ∈ Good
    · simpa only [a,sig,if_pos hx,if_pos ht] using he t ht x hx
    · simpa only [a,sig,if_pos hx,if_neg ht,Real.sq_sqrt hc.le] using (le_rfl : c ≤ c)
  have hEnd (t : ℝ) : a (t,l)=0 ∧ a (t,r)=0 ∧ v (t,l)=0 ∧ v (t,r)=0 := by
    simp [a,v]
  have htxm := d.finite_stoppingTime_measurable ℱ tx htx
  have htym := d.finite_stoppingTime_measurable ℱ ty hty
  let ν := μ.prod (volume.restrict (Ioc 0 d.T))
  have hTime : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ∈ Ioc 0 d.T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hTimeGood : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ∈ Good := Measure.quasiMeasurePreserving_snd.ae hfull
  have hClamp (w : Ω × ℝ) (hw : w.2 ∈ Ioc 0 d.T) :
      (scalarTimeClamp d.T hT.le w.2).val = w.2 :=
    scalarTimeClamp_value d.T hT.le w.2 (Ioc_subset_Icc_self hw)
  have hNull (u : Ω → Icc (0 : ℝ) d.T) (hu : Measurable u) :
      ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≠ (u w.1).val := by
    have hm : MeasurableSet {w : Ω × ℝ | w.2 ≠ (u w.1).val} :=
      (measurableSet_eq_fun measurable_snd (measurable_subtype_coe.comp (hu.comp measurable_fst))).compl
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    exact ae_of_all _ (fun ξ => ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) (u ξ).val))
  have hMeas (P : Ω → C(Icc (0 : ℝ) d.T,ℝ)) (hP : StronglyAdapted ℱ (fun t ξ => P ξ t)) :
      Measurable (fun z : ℝ × Ω => b (z.1,P z.2 (scalarTimeClamp d.T hT.le z.1))) := by
    have hp : Measurable P := ContinuousMap.measurable_iff_eval.2
      (fun t => ((hP t).mono (ℱ.le t)).measurable)
    have hEva : Continuous (Function.uncurry (fun (f : C(Icc (0 : ℝ) d.T,ℝ))
        (s : Icc (0 : ℝ) d.T) => f s)) := continuous_eval
    exact hb.comp (measurable_fst.prodMk (hEva.measurable.comp
      ((hp.comp measurable_snd).prodMk ((scalarTimeClamp d.T hT.le).continuous.measurable.comp measurable_fst))))
  have hData (P M : Ω → C(Icc (0 : ℝ) d.T,ℝ))
      (hs : StronglyAdapted ℱ (fun t ξ => P ξ t))
      (hp : IsStronglyProgressive ℱ (fun t ξ => σ (t.val,P ξ t)))
      (hPM : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
        (d.progressiveRealExtension hT.le (fun t ξ => σ (t.val,P ξ t))) M)
      (hEq : ∀ᵐ ξ ∂μ, ∀ t, P ξ t = P ξ ⟨0,le_rfl,hT.le⟩+M ξ t+
        ∫ s in Ioc 0 t.val,b (s,P ξ (scalarTimeClamp d.T hT.le s)))
      (u : Ω → Icc (0 : ℝ) d.T) (hu : IsStoppingTime ℱ (fun ξ => (u ξ : WithTop (Icc (0 : ℝ) d.T))))
      (k : Ω → ℝ) (hk : StronglyMeasurable[ℱ t₀] k)
      (hk₀ : ∀ᵐ ξ ∂μ, (u ξ).val > 0 → k ξ=0)
      (hPbd : ∀ᵐ ξ ∂μ, ∀ t, translate P k ξ (min t (u ξ)) ∈ Icc l r) :
      ∃ Q : BoundedScalarItoData μ ℱ R' B,
        Q.state = (fun t ξ => translate P k ξ (min t (u ξ))) ∧
        Q.mart = (fun t ξ => M ξ (min t (u ξ))) ∧
        Q.drift = d.stoppedBracketDensity (fun s ξ => b (s,P ξ (scalarTimeClamp d.T hT.le s))) u ∧
        Q.diff = d.stoppedBracketDensity (fun s ξ => S (s,P ξ (scalarTimeClamp d.T hT.le s))) u := by
    have hS : ∀ᵐ ξ ∂μ, ∀ t, |translate P k ξ (min t (u ξ))| ≤ R := by
      filter_upwards [hPbd] with ξ hξ t
      obtain ⟨hl,hr⟩ := hξ t
      exact abs_le.mpr ⟨by dsimp [R]; linarith only [hl,neg_abs_le l,abs_nonneg r],
        by dsimp [R]; linarith only [hr,le_abs_self r,abs_nonneg l]⟩
    let B₀ := fun s ξ => b (s,P ξ (scalarTimeClamp d.T hT.le s))
    have hbd : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (u w.1).val → |B₀ w.2 w.1| ≤ B ∧
        |d.progressiveRealExtension hT.le (fun t ξ => σ (t.val,P ξ t)) w.2 w.1| ≤ A := by
      filter_upwards [hTime,hTimeGood,Measure.quasiMeasurePreserving_fst.ae hPbd,
        Measure.quasiMeasurePreserving_fst.ae hk₀] with w hw hg hpw hk₀w hle
      let t := scalarTimeClamp d.T hT.le w.2
      have hh : t ≤ u w.1 := by change t.val ≤ _; rwa [hClamp w hw]
      have hpw' := hpw t
      rw [min_eq_left hh] at hpw'
      change P w.1 t+k w.1 ∈ Icc l r at hpw'
      rw [hk₀w (hw.1.trans_le hle),add_zero] at hpw'
      obtain ⟨h₁,h₂⟩ := hAB w.2 (P w.1 t) hg hpw'
      refine ⟨h₂,?_⟩
      change |σ (t.val,P w.1 t)| ≤ A
      rwa [hClamp w hw]
    have hEq' : ∀ᵐ ξ ∂μ, ∀ t, translate P k ξ t =
        translate P k ξ t₀+M ξ t+∫ s in Ioc 0 t.val,B₀ s ξ := by
      filter_upwards [hEq] with ξ hξ t
      change P ξ t+k ξ = P ξ t₀+k ξ+M ξ t+∫ s in Ioc 0 t.val,B₀ s ξ
      rw [hξ t]
      ring
    obtain ⟨Q,hQx,hQm,hQb,hQσ⟩ := d.exists_scalar_stopped_ito_data (hT := hT) hcomplete W
      (fun t ξ => σ (t.val,P ξ t)) hW hWc hp (translate P k) M (hAdapt P hs k hk) B₀ (hMeas P hs) hEq'
      hPM u hu R B A hR hB hA hS hbd
    exact ⟨Q,hQx,hQm,hQb,hQσ⟩
  have hFields (P : Ω → C(Icc (0 : ℝ) d.T,ℝ)) (k : Ω → ℝ) (u : Ω → Icc (0 : ℝ) d.T)
      (hk₀ : ∀ᵐ ξ ∂μ, (u ξ).val > 0 → k ξ=0) :
      ∀ᵐ w : Ω × ℝ ∂ν,
        d.stoppedBracketDensity (fun s ξ => S (s,P ξ (scalarTimeClamp d.T hT.le s))) u w.2 w.1 =
          d.stoppedBracketDensity (fun s ξ => sig (s,translate P k ξ (scalarTimeClamp d.T hT.le s))) u w.2 w.1 ∧
        d.stoppedBracketDensity (fun s ξ => b (s,P ξ (scalarTimeClamp d.T hT.le s))) u w.2 w.1 =
          d.stoppedBracketDensity (fun s ξ => β (s,translate P k ξ (scalarTimeClamp d.T hT.le s))) u w.2 w.1 := by
    filter_upwards [hTime,hTimeGood,Measure.quasiMeasurePreserving_fst.ae hk₀] with w hw hg hz
    by_cases h : w.2 ≤ (u w.1).val
    · simp [stoppedBracketDensity,h,translate,hz (hw.1.trans_le h),sig,β,hg,hSS _ (Ioc_subset_Icc_self hw)]
    · simp [stoppedBracketDensity,h]
  have hBds (P : Ω → C(Icc (0 : ℝ) d.T,ℝ)) (u : Ω → Icc (0 : ℝ) d.T)
      (hP : ∀ᵐ ξ ∂μ, ∀ t, P ξ (min t (u ξ)) ∈ Icc l r) :
      ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (u w.1).val →
        P w.1 (scalarTimeClamp d.T hT.le w.2) ∈ Icc l r ∧
        |sig (w.2,P w.1 (scalarTimeClamp d.T hT.le w.2))| ≤ A ∧
        |β (w.2,P w.1 (scalarTimeClamp d.T hT.le w.2))| ≤ B := by
    filter_upwards [hTime,Measure.quasiMeasurePreserving_fst.ae hP] with w hw hpw hle
    let t := scalarTimeClamp d.T hT.le w.2
    have hh : t ≤ u w.1 := by change t.val ≤ _; rwa [hClamp w hw]
    have hmem := hpw t
    rw [min_eq_left hh] at hmem
    exact ⟨hmem,hComp w.2 (P w.1 t) hmem⟩
  have hSub (P : Ω → C(Icc (0 : ℝ) d.T,ℝ)) (u τ : Ω → Icc (0 : ℝ) d.T)
      (hle : ∀ ξ, u ξ ≤ τ ξ) (hP : ∀ᵐ ξ ∂μ, ∀ t, P ξ (min t (τ ξ)) ∈ Icc l r) :
      ∀ᵐ ξ ∂μ, ∀ t, P ξ (min t (u ξ)) ∈ Icc l r := by
    filter_upwards [hP] with ξ hξ t
    simpa only [min_eq_left ((min_le_right t (u ξ)).trans (hle ξ))] using hξ (min t (u ξ))
  have hTest (P M : Ω → C(Icc (0 : ℝ) d.T,ℝ))
      (hs : StronglyAdapted ℱ (fun t ξ => P ξ t))
      (hp : IsStronglyProgressive ℱ (fun t ξ => σ (t.val,P ξ t)))
      (hPM : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
        (d.progressiveRealExtension hT.le (fun t ξ => σ (t.val,P ξ t))) M)
      (hEq : ∀ᵐ ξ ∂μ, ∀ t, P ξ t = P ξ ⟨0,le_rfl,hT.le⟩+M ξ t+
        ∫ s in Ioc 0 t.val,b (s,P ξ (scalarTimeClamp d.T hT.le s)))
      (τ : Ω → Icc (0 : ℝ) d.T) (hτm : Measurable τ)
      (k : Ω → ℝ) (hk : StronglyMeasurable[ℱ t₀] k)
      (hk₀ : ∀ᵐ ξ ∂μ, (τ ξ).val > 0 → k ξ=0)
      (hPbd : ∀ᵐ ξ ∂μ, ∀ t, translate P k ξ (min t (τ ξ)) ∈ Icc l r)
      (hPi : ∀ᵐ ξ ∂μ, ∀ t < τ ξ, translate P k ξ t ∈ Ioo l r)
      (u : Ω → Icc (0 : ℝ) d.T) (hu : IsStoppingTime ℱ (fun ξ => (u ξ : WithTop (Icc (0 : ℝ) d.T))))
      (hle : ∀ ξ, u ξ ≤ τ ξ)
      (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (t : Icc (0 : ℝ) d.T) :
      HasScalarExpectedStoppedTest hT.le μ (translate P k) u
        φ (fun z => a z/2*deriv (deriv φ) z.2+v z*deriv φ z.2) t := by
    have huB := hSub (translate P k) u τ hle hPbd
    have hu₀ : ∀ᵐ ξ ∂μ, (u ξ).val > 0 → k ξ=0 :=
      hk₀.mono (fun ξ hξ hu => hξ (hu.trans_le (hle ξ)))
    obtain ⟨Q,hQx,_,hQb,hQσ⟩ := hData P M hs hp hPM hEq u hu k hk hu₀ huB
    have hf : ∀ᵐ w : Ω × ℝ ∂ν,
        Q.diff w.2 w.1 = d.stoppedBracketDensity
            (fun r ξ => sig (r,translate P k ξ (scalarTimeClamp d.T hT.le r))) u w.2 w.1 ∧
        Q.drift w.2 w.1 = d.stoppedBracketDensity
            (fun r ξ => β (r,translate P k ξ (scalarTimeClamp d.T hT.le r))) u w.2 w.1 := by
      rw [hQσ,hQb]
      exact hFields P k u hu₀
    have h := d.scalar_expected_ito_stop (hT := hT) (translate P k) u sig β A B hA hB
      ((hBds (translate P k) u huB).mono (fun _ hw hw' => (hw hw').2))
      R' B hR' hB Q hQx hf φ hφ hφc t
    unfold HasScalarExpectedStoppedTest at h ⊢
    rw [h]
    apply integral_congr_ae
    have hμ : μ.prod (volume.restrict (Ioc 0 t.val)) ≤ ν :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioc_subset_Ioc_right t.2.2) le_rfl)
    filter_upwards [ae_mono hμ (hNull τ hτm),ae_mono hμ hTime,
      ae_mono hμ (Measure.quasiMeasurePreserving_fst.ae hPi)] with w hn hw hi
    by_cases hw' : w.2 ≤ (u w.1).val
    · have hlt : scalarTimeClamp d.T hT.le w.2 < τ w.1 := by
        change (scalarTimeClamp d.T hT.le w.2).val < _
        rw [hClamp w hw]
        exact lt_of_le_of_ne (hw'.trans (hle w.1)) hn
      simp only [if_pos hw',a,v,if_pos (hi _ hlt)]
    · simp only [if_neg hw']
  let τ := fun ξ => min (tx ξ) (ty ξ)
  have hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop (Icc (0 : ℝ) d.T))) := by
    simpa only [τ,WithTop.coe_min] using htx.min hty
  have hxτ (ξ : Ω) : τ ξ ≤ tx ξ := min_le_left _ _
  have hyτ (ξ : Ω) : τ ξ ≤ ty ξ := min_le_right _ _
  have hxb : ∀ᵐ ξ ∂μ, ∀ t, X' ξ (min t (tx ξ)) ∈ Icc l r :=
    hpath.mono (fun _ hw t => (hw.1 t).1)
  have hyb : ∀ᵐ ξ ∂μ, ∀ t, Y' ξ (min t (ty ξ)) ∈ Icc l r :=
    hpath.mono (fun _ hw t => (hw.1 t).2)
  have hXτ := hSub X' τ tx hxτ hxb
  have hYτ := hSub Y' τ ty hyτ hyb
  have hx₀ : ∀ᵐ ξ ∂μ, (τ ξ).val > 0 → dx ξ=0 :=
    hzero.mono (fun ξ hx h => hx.1 (h.trans_le (hxτ ξ)))
  have hy₀ : ∀ᵐ ξ ∂μ, (τ ξ).val > 0 → dy ξ=0 :=
    hzero.mono (fun ξ hx h => hx.2 (h.trans_le (hyτ ξ)))
  have hM :
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t,
        HasScalarExpectedStoppedTest hT.le μ (scalarMaximumPath X' Y') τ φ
          (fun z => a z/2*deriv (deriv φ) z.2+v z*deriv φ z.2) t := by
    intro φ hφ hφc t
    obtain ⟨P,hPX,hPJ,hPb,hPS⟩ := hData X J hX hXσ hJ hEX τ hτ dx hdx hx₀ hXτ
    obtain ⟨Q,hQY,hQN,hQb,hQS⟩ := hData Y N hY hYσ hN hEY τ hτ dy hdy hy₀ hYτ
    let V := fun t ξ => W (min t (τ ξ)) ξ
    let θ := d.stoppedBracketDensity (fun _ _ => 1) τ
    obtain ⟨hJM,hJI,_⟩ := d.finite_scalar_integral_at_bounded_stop (hT := hT)
      hcomplete W (fun t ξ => σ (t.val,X ξ t)) hW hWc hXσ J hJ τ hτ A hA
      (by
        filter_upwards [hTime,hTimeGood,Measure.quasiMeasurePreserving_fst.ae hx₀,hBds X' τ hXτ] with w hw hg h₀ hb h
        have hK := h₀ (hw.1.trans_le h)
        simpa only [X',translate,ContinuousMap.coe_mk,hK,add_zero,sig,if_pos hg,progressiveRealExtension,hClamp w hw] using (hb h).2.1)
    obtain ⟨hNM,hNI,_⟩ := d.finite_scalar_integral_at_bounded_stop (hT := hT)
      hcomplete W (fun t ξ => σ (t.val,Y ξ t)) hW hWc hYσ N hN τ hτ A hA
      (by
        filter_upwards [hTime,hTimeGood,Measure.quasiMeasurePreserving_fst.ae hy₀,hBds Y' τ hYτ] with w hw hg h₀ hb h
        have hK := h₀ (hw.1.trans_le h)
        simpa only [Y',translate,ContinuousMap.coe_mk,hK,add_zero,sig,if_pos hg,progressiveRealExtension,hClamp w hw] using (hb h).2.1)
    obtain ⟨hVM,hV₂,hθi,hVQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ W hW.martingale
      hW.square_martingale hW.memLp_two hWc τ hτ
    have hθm := d.stoppedBracketDensity_measurable (fun _ _ => 1) measurable_const τ
      (d.finite_stoppingTime_measurable ℱ τ hτ)
    have hθ₀ (s : ℝ) (ξ : Ω) : 0 ≤ θ s ξ := by
      by_cases h : s ≤ (τ ξ).val <;> simp [θ,stoppedBracketDensity,h]
    have hVc (ξ : Ω) : Continuous (V · ξ) := (hWc ξ).comp (continuous_id.min continuous_const)
    obtain ⟨_,hCross⟩ := d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ V V θ θ θ
      hVM hVM hθm hθm hθm hθi hθi (ae_of_all _ (fun w => ⟨hθ₀ _ _,hθ₀ _ _,by rw [pow_two]⟩))
      hVQ hVQ (by simpa only [pow_two] using hVQ) hV₂ hV₂ hVc hVc
      (fun t ξ => σ (t.val,X ξ t)) (fun t ξ => σ (t.val,Y ξ t))
      (fun t ξ => J ξ (min t (τ ξ))) (fun t ξ => N ξ (min t (τ ξ))) hXσ hYσ hJI hNI hJM hNM
    have hprod (s : ℝ) (ξ : Ω) : P.diff s ξ*Q.diff s ξ =
        S (s,X ξ (scalarTimeClamp d.T hT.le s))*S (s,Y ξ (scalarTimeClamp d.T hT.le s))*θ s ξ := by
      by_cases h : s ≤ (τ ξ).val <;> simp [hPS,hQS,θ,stoppedBracketDensity,h]
    have hPQ : Martingale (fun t ξ => P.mart t ξ*Q.mart t ξ -
      ∫ s in Ioc 0 t.val,P.diff s ξ*Q.diff s ξ) ℱ μ := by
      simp only [hPJ,hQN,hprod]
      simpa only [hcomplete,progressiveRealExtension,S] using hCross
    have hBounds : ∀ᵐ w : Ω × ℝ ∂ν,
        let u := scalarTimeClamp d.T hT.le w.2
        ∀ _ : w.2 ≤ (τ w.1).val,
          |sig (w.2,X' w.1 u)| ≤ A ∧ |sig (w.2,Y' w.1 u)| ≤ A ∧
          |β (w.2,X' w.1 u)| ≤ B ∧ |β (w.2,Y' w.1 u)| ≤ B ∧
          |sig (w.2,X' w.1 u)-sig (w.2,Y' w.1 u)| ≤ K*|X' w.1 u-Y' w.1 u| := by
      filter_upwards [hBds X' τ hXτ,hBds Y' τ hYτ] with w hx hy
      dsimp only
      intro hh
      obtain ⟨hx',hx₁,hx₂⟩ := hx hh
      obtain ⟨hy',hy₁,hy₂⟩ := hy hh
      refine ⟨hx₁,hy₁,hx₂,hy₂,?_⟩
      by_cases hg : w.2 ∈ Good
      · simpa only [sig,if_pos hg] using hLip w.2 hg _ _ hx' hy'
      · simpa only [sig,if_neg hg,sub_self,abs_zero] using mul_nonneg hK (abs_nonneg _)
    have h := d.scalar_maximum_expected_ito_common_stop_ae (hT := hT) τ
      (fun t ξ => X' ξ t) (fun t ξ => Y' ξ t) sig β A B K hA hB hK hBounds
      R' B hR' hB P Q hPX hQY (by
        filter_upwards [hFields X dx τ hx₀,hFields Y dy τ hy₀] with w hx hy
        rw [hPS,hQS,hPb,hQb]
        exact ⟨hx.1,hy.1,hx.2,hy.2⟩) hPQ t₀ t t.2.1 φ hφ hφc
    dsimp only at h
    have hMin (ξ : Ω) : min t₀ (τ ξ) = t₀ := min_eq_left (τ ξ).2.1
    simp only [hMin] at h
    unfold HasScalarExpectedStoppedTest
    simp only [scalarMaximumPath,ContinuousMap.coe_mk]
    rw [h]
    apply integral_congr_ae
    have hμ : μ.prod (volume.restrict (Ioc 0 t.val)) ≤ ν :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioc_subset_Ioc_right t.2.2) le_rfl)
    filter_upwards [ae_mono hμ (hNull tx htxm),ae_mono hμ (hNull ty htym),
      ae_mono hμ hTime,ae_mono hμ (Measure.quasiMeasurePreserving_fst.ae hinterior)] with w hn₁ hn₂ hw hi
    by_cases hle : w.2 ≤ (τ w.1).val
    · let u := scalarTimeClamp d.T hT.le w.2
      have hltx : u < tx w.1 := by
        change u.val < _
        rw [hClamp w hw]
        exact lt_of_le_of_ne (hle.trans (hxτ w.1)) hn₁
      have hlty : u < ty w.1 := by
        change u.val < _
        rw [hClamp w hw]
        exact lt_of_le_of_ne (hle.trans (hyτ w.1)) hn₂
      obtain ⟨hx₁,hx₂⟩ := hi.1 u hltx
      obtain ⟨hy₁,hy₂⟩ := hi.2 u hlty
      have hio : max (X' w.1 u) (Y' w.1 u) ∈ Ioo l r :=
        ⟨hx₁.trans_le (le_max_left _ _),max_lt hx₂ hy₂⟩
      change (if w.2 ≤ (τ w.1).val then _ else 0) = (if w.2 ≤ (τ w.1).val then
        a (w.2,max (X' w.1 u) (Y' w.1 u))/2*deriv (deriv φ) (max (X' w.1 u) (Y' w.1 u))+
          v (w.2,max (X' w.1 u) (Y' w.1 u))*deriv φ (max (X' w.1 u) (Y' w.1 u)) else 0)
      rw [if_pos hle,if_pos hle]
      simp only [a,v,if_pos hio]
      ring
    · simp only [if_neg hle]
  have hinit' : ∀ᵐ ξ ∂μ, X' ξ t₀=Y' ξ t₀ := by
    filter_upwards [hinit,hshift] with ξ hx hk
    change X ξ t₀+dx ξ=Y ξ t₀+dy ξ
    rw [hx,hk]
  have hEq := scalar_paths_ae_eq_until_common_exit_of_stopped_tests hT μ ℱ X' Y'
    (hAdapt X hX dx hdx) (hAdapt Y hY dy hdy) tx ty htx hty htxm htym
    l r hlr hpath hinit' a v ha hv (A^2) B c hc hab he' hEnd hM
    (hTest X J hX hXσ hJ hEX tx htxm dx hdx (hzero.mono (fun _ h => h.1)) hxb
      (hinterior.mono (fun _ h => h.1)))
    (hTest Y N hY hYσ hN hEY ty htym dy hdy (hzero.mono (fun _ h => h.2)) hyb
      (hinterior.mono (fun _ h => h.2)))
  filter_upwards [hEq,hshift] with ξ hξ hk t
  have hh := hξ t
  change X ξ (min t (τ ξ))+dx ξ = Y ξ (min t (τ ξ))+dy ξ at hh
  rw [hk] at hh
  exact add_right_cancel hh

/-- Equality up to the first exit of either scalar trajectory, with
no support restriction on the common initial law. Initial points
outside the compact interval have exit time zero. -/
theorem OriginalLSVCoefficientValues.scalar_factor_ae_eq_until_interval_exit
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ ξ, Continuous (W · ξ))
    (X Y J N : Ω → C(Icc (0 : ℝ) d.T,ℝ))
    (hX : StronglyAdapted ℱ (fun t ξ => X ξ t)) (hY : StronglyAdapted ℱ (fun t ξ => Y ξ t))
    (σ b : ℝ × ℝ → ℝ) (hσ : Measurable σ) (hb : Measurable b)
    (hXσ : IsStronglyProgressive ℱ (fun t ξ => σ (t.val,X ξ t)))
    (hYσ : IsStronglyProgressive ℱ (fun t ξ => σ (t.val,Y ξ t)))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ξ => σ (t.val,X ξ t))) J)
    (hN : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ξ => σ (t.val,Y ξ t))) N)
    (hEX : ∀ᵐ ξ ∂μ, ∀ t, X ξ t = X ξ ⟨0,le_rfl,hT.le⟩ + J ξ t +
      ∫ r in Ioc 0 t.val,b (r,X ξ (scalarTimeClamp d.T hT.le r)))
    (hEY : ∀ᵐ ξ ∂μ, ∀ t, Y ξ t = Y ξ ⟨0,le_rfl,hT.le⟩ + N ξ t +
      ∫ r in Ioc 0 t.val,b (r,Y ξ (scalarTimeClamp d.T hT.le r)))
    (l r : ℝ) (hlr : l ≤ r)
    (hinit : ∀ᵐ ξ ∂μ, X ξ ⟨0,le_rfl,hT.le⟩ = Y ξ ⟨0,le_rfl,hT.le⟩)
    (A B c K : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hK : 0 ≤ K)
    (Good : Set ℝ) (hGood : MeasurableSet Good)
    (hfull : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T), t ∈ Good)
    (hAG : c ≤ A^2)
    (hAB : ∀ (t x : ℝ), t ∈ Good → x ∈ Icc l r → |σ (t,x)| ≤ A ∧ |b (t,x)| ≤ B)
    (he : ∀ t ∈ Good, ∀ x ∈ Ioo l r, c ≤ σ (t,x)^2)
    (hLip : ∀ t ∈ Good, ∀ x y, x ∈ Icc l r → y ∈ Icc l r →
      |σ (t,x)-σ (t,y)| ≤ K*|x-y|) :
    let tx := fun ξ => scalarIntervalExit hT.le l r (X ξ)
    let ty := fun ξ => scalarIntervalExit hT.le l r (Y ξ)
    ∀ᵐ ξ ∂μ, ∀ t, X ξ (min t (min (tx ξ) (ty ξ))) = Y ξ (min t (min (tx ξ) (ty ξ))) := by
  intro tx ty
  classical
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let k := scalarIntervalInitialShift l r
  let dx := fun ξ => k (X ξ t₀)
  let dy := fun ξ => k (Y ξ t₀)
  have hk : Measurable k := scalarIntervalInitialShift_measurable l r
  have hdx : StronglyMeasurable[ℱ t₀] dx := (hk.comp (hX t₀).measurable).stronglyMeasurable
  have hdy : StronglyMeasurable[ℱ t₀] dy := (hk.comp (hY t₀).measurable).stronglyMeasurable
  have hshift : ∀ᵐ ξ ∂μ, dx ξ=dy ξ := hinit.mono (fun _ hx => congrArg k hx)
  have htx : IsStoppingTime ℱ (fun ξ => (tx ξ : WithTop (Icc (0 : ℝ) d.T))) :=
    scalarIntervalExit_isStoppingTime ℱ X hX l r
  have hty : IsStoppingTime ℱ (fun ξ => (ty ξ : WithTop (Icc (0 : ℝ) d.T))) :=
    scalarIntervalExit_isStoppingTime ℱ Y hY l r
  have hGeom (P : C(Icc (0 : ℝ) d.T,ℝ)) := scalarIntervalExit_shifted_path hT.le l r hlr P
  exact d.scalar_factor_ae_eq_until_compact_exits (hT := hT) μ ℱ hcomplete W hW hWc X Y J N hX hY
    σ b hσ hb hXσ hYσ hJ hN hEX hEY tx ty htx hty l r hlr dx dy hdx hdy
    (ae_of_all _ (fun ξ => ⟨(hGeom (X ξ)).1,(hGeom (Y ξ)).1⟩))
    (ae_of_all _ (fun ξ => ⟨fun t => ⟨(hGeom (X ξ)).2.1 t,(hGeom (Y ξ)).2.1 t⟩,
      (hGeom (X ξ)).2.2.1,(hGeom (Y ξ)).2.2.1⟩))
    (ae_of_all _ (fun ξ => ⟨(hGeom (X ξ)).2.2.2,(hGeom (Y ξ)).2.2.2⟩))
    hinit hshift A B c K hA hB hc hK Good hGood hfull hAG hAB he hLip

end LSV
