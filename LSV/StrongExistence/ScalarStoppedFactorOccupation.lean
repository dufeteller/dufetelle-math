/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarLocalItoExpected

/-! Occupation-null replacements of the scalar diffusion can be tested
on the original stopped solutions before computing a Lipschitz comparison. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 6500000

namespace LSV.OriginalLSVCoefficientValues

/-- A space-time null exceptional set is not visited for positive
Lebesgue time before the exit of a uniformly elliptic compact interval.
The bound is obtained directly from the forward tests of the original
scalar integral, so no regularity of the diffusion is needed. -/
theorem scalar_factor_occupation_ae_before_interval_exit
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ ξ, Continuous (W · ξ))
    (X J : Ω → C(Icc (0 : ℝ) d.T,ℝ))
    (hX : StronglyAdapted ℱ (fun t ξ => X ξ t))
    (σ b : ℝ × ℝ → ℝ) (hσ : Measurable σ) (hb : Measurable b)
    (hp : IsStronglyProgressive ℱ (fun t ξ => σ (t.val,X ξ t)))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ξ => σ (t.val,X ξ t))) J)
    (hEq : ∀ᵐ ξ ∂μ, ∀ t, X ξ t = X ξ ⟨0,le_rfl,hT.le⟩ + J ξ t +
      ∫ s in Ioc 0 t.val,b (s,X ξ (scalarTimeClamp d.T hT.le s)))
    (l r : ℝ) (hlr : l ≤ r) (A B c : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (hAB : ∀ t ∈ Icc 0 d.T, ∀ x ∈ Icc l r, |σ (t,x)| ≤ A ∧ |b (t,x)| ≤ B)
    (he : ∀ t ∈ Ioc 0 d.T, ∀ x ∈ Ioo l r, c ≤ σ (t,x)^2)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E)
    (hE₀ : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T), ∀ᵐ x ∂volume.restrict (Ioo l r), (t,x) ∈ E) :
    ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      w.2 < (scalarIntervalExit hT.le l r (X w.1)).val →
        (w.2,X w.1 (scalarTimeClamp d.T hT.le w.2)) ∈ E := by
  let tx := fun ξ => scalarIntervalExit hT.le l r (X ξ)
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let k := fun ξ => scalarIntervalInitialShift l r (X ξ t₀)
  let Y : Ω → C(Icc (0 : ℝ) d.T,ℝ) := fun ξ =>
    ⟨fun t => X ξ t+k ξ,(X ξ).continuous.add continuous_const⟩
  have hk : StronglyMeasurable[ℱ t₀] k :=
    ((scalarIntervalInitialShift_measurable l r).comp (hX t₀).measurable).stronglyMeasurable
  have hY : StronglyAdapted ℱ (fun t ξ => Y ξ t) := fun t => (hX t).add (hk.mono (ℱ.mono t.2.1))
  let ν := μ.prod (volume.restrict (Ioc 0 d.T))
  let κ := volume.restrict (Ioc 0 d.T)
  let S := fun z : ℝ × ℝ => σ ((scalarTimeClamp d.T hT.le z.1).val,z.2)
  let D := fun z : ℝ × ℝ => b ((scalarTimeClamp d.T hT.le z.1).val,z.2)
  have hcTm : Measurable (fun z : ℝ × ℝ => ((scalarTimeClamp d.T hT.le z.1).val,z.2)) :=
    (measurable_subtype_coe.comp ((scalarTimeClamp d.T hT.le).continuous.measurable.comp
      measurable_fst)).prodMk measurable_snd
  have hSm := hσ.comp hcTm
  have hDm := hb.comp hcTm
  have hclamp (t : ℝ) (ht : t ∈ Icc 0 d.T) : (scalarTimeClamp d.T hT.le t).val = t :=
    scalarTimeClamp_value d.T hT.le t ht
  have hyEq : ∀ᵐ ξ ∂μ, ∀ t, Y ξ t = Y ξ t₀+J ξ t+
      ∫ s in Ioc 0 t.val,D (s,X ξ (scalarTimeClamp d.T hT.le s)) := by
    filter_upwards [hEq] with ξ hξ t
    have hh : (∫ s in Ioc 0 t.val,D (s,X ξ (scalarTimeClamp d.T hT.le s))) =
        ∫ s in Ioc 0 t.val,b (s,X ξ (scalarTimeClamp d.T hT.le s)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
      dsimp only [D]
      rw [hclamp s ⟨hs.1.le,hs.2.trans t.2.2⟩]
    change X ξ t+k ξ = X ξ t₀+k ξ+J ξ t+
      ∫ s in Ioc 0 t.val,D (s,X ξ (scalarTimeClamp d.T hT.le s))
    rw [hh]
    linarith only [hξ t]
  have hTime : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ∈ Ioc 0 d.T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have htx : IsStoppingTime ℱ (fun ξ => (tx ξ : WithTop (Icc (0 : ℝ) d.T))) :=
    scalarIntervalExit_isStoppingTime ℱ X hX l r
  have htxm := d.finite_stoppingTime_measurable ℱ tx htx
  have hZero (ξ : Ω) : (tx ξ).val > 0 → k ξ=0 :=
    (scalarIntervalExit_shifted_path hT.le l r hlr (X ξ)).1
  have hPath (ξ : Ω) : (∀ t, Y ξ (min t (tx ξ)) ∈ Icc l r) ∧
      ((tx ξ).val < d.T → Y ξ (tx ξ)=l ∨ Y ξ (tx ξ)=r) ∧
      ∀ t < tx ξ, Y ξ t ∈ Ioo l r :=
    (scalarIntervalExit_shifted_path hT.le l r hlr (X ξ)).2
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2
    (fun t => ((hX t).mono (ℱ.le t)).measurable)
  have hYm : Measurable Y := ContinuousMap.measurable_iff_eval.2
    (fun t => ((hY t).mono (ℱ.le t)).measurable)
  have heval : Continuous (Function.uncurry (fun (f : C(Icc (0 : ℝ) d.T,ℝ))
      (s : Icc (0 : ℝ) d.T) => f s)) := continuous_eval
  have hBy : Measurable (fun z : ℝ × Ω => D (z.1,X z.2 (scalarTimeClamp d.T hT.le z.1))) :=
    hDm.comp (measurable_fst.prodMk (heval.measurable.comp
      ((hXm.comp measurable_snd).prodMk ((scalarTimeClamp d.T hT.le).continuous.measurable.comp measurable_fst))))
  let R := |l|+|r|
  have hR : 0 ≤ R := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hBound : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (tx w.1).val →
      let u := scalarTimeClamp d.T hT.le w.2
      k w.1=0 ∧ |S (w.2,X w.1 u)| ≤ A ∧ |D (w.2,X w.1 u)| ≤ B := by
    filter_upwards [hTime] with w hw hle
    let u := scalarTimeClamp d.T hT.le w.2
    have hu : u ≤ tx w.1 := by change u.val ≤ _; rwa [hclamp _ (Ioc_subset_Icc_self hw)]
    have hk₀ := hZero w.1 (hw.1.trans_le hle)
    have hmem := (hPath w.1).1 u
    rw [min_eq_left hu] at hmem
    change X w.1 u+k w.1 ∈ Icc l r at hmem
    rw [hk₀,add_zero] at hmem
    exact ⟨hk₀,hAB _ u.2 _ hmem⟩
  obtain ⟨Q,hQx,_,hQb,hQσ⟩ := d.exists_scalar_stopped_ito_data (hT := hT) hcomplete W
    (fun t ξ => σ (t.val,X ξ t)) hW hWc hp Y J hY _ hBy hyEq hJ tx htx R B A hR hB hA
    (ae_of_all _ (fun ξ t => by
      obtain ⟨h₁,h₂⟩ := (hPath ξ).1 t
      exact abs_le.mpr ⟨by dsimp [R]; linarith only [h₁,neg_abs_le l,abs_nonneg r],
        by dsimp [R]; linarith only [h₂,le_abs_self r,abs_nonneg l]⟩))
    (hBound.mono (fun _ hw hp => ⟨(hw hp).2.2,(hw hp).2.1⟩))
  have hTestBound : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (tx w.1).val →
      let u := scalarTimeClamp d.T hT.le w.2
      |S (w.2,Y w.1 u)| ≤ A ∧ |D (w.2,Y w.1 u)| ≤ B := by
    filter_upwards [hBound] with w hw hle
    obtain ⟨h₀,hA',hB'⟩ := hw hle
    simpa only [Y,ContinuousMap.coe_mk,h₀,add_zero] using ⟨hA',hB'⟩
  have hFields : ∀ᵐ w : Ω × ℝ ∂ν,
      Q.diff w.2 w.1 =
        d.stoppedBracketDensity (fun s ξ => S (s,Y ξ (scalarTimeClamp d.T hT.le s))) tx w.2 w.1 ∧
      Q.drift w.2 w.1 =
        d.stoppedBracketDensity (fun s ξ => D (s,Y ξ (scalarTimeClamp d.T hT.le s))) tx w.2 w.1 := by
    rw [hQσ,hQb]
    filter_upwards [hBound] with w hw
    by_cases h : w.2 ≤ (tx w.1).val
    · simp [Y,S,D,progressiveRealExtension,stoppedBracketDensity,h,(hw h).1]
    · simp [stoppedBracketDensity,h]
  let a := fun z : ℝ × ℝ => if z.2 ∈ Ioo l r then S z^2 else 0
  let b₀ := fun z : ℝ × ℝ => if z.2 ∈ Ioo l r then D z else 0
  have ha : Measurable a := (hSm.pow_const 2).ite (measurable_snd measurableSet_Ioo) measurable_const
  have hb₀ : Measurable b₀ := hDm.ite (measurable_snd measurableSet_Ioo) measurable_const
  have hob (w : ℝ × ℝ) : a w ∈ Icc 0 (A^2) ∧ |b₀ w| ≤ B := by
    by_cases hw : w.2 ∈ Ioo l r
    · obtain ⟨h₁,h₂⟩ := hAB _ (scalarTimeClamp d.T hT.le w.1).2 w.2 (Ioo_subset_Icc_self hw)
      have hs : |S w| ≤ A := h₁
      simp only [a,b₀,if_pos hw]
      exact ⟨⟨sq_nonneg _,by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2⟩,h₂⟩
    · simpa only [a,b₀,if_neg hw,abs_zero] using And.intro
        (show (0 : ℝ) ∈ Icc 0 (A^2) from ⟨le_rfl,sq_nonneg _⟩) hB
  have hBoundary (t : ℝ) : a (t,l)=0 ∧ a (t,r)=0 ∧ b₀ (t,l)=0 ∧ b₀ (t,r)=0 := by
    simp [a,b₀]
  have hNoGraph : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≠ (tx w.1).val := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_snd (measurable_subtype_coe.comp (htxm.comp measurable_fst))).compl).mpr
    exact ae_of_all _ (fun ξ => ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) (tx ξ).val))
  let Z := fun ξ => scalarStoppedPath (tx ξ) (Y ξ)
  have hZm : Measurable Z := ContinuousMap.measurable_iff_eval.2 (fun t =>
    heval.measurable.comp (hYm.prodMk (measurable_const.min htxm)))
  let q := scalarProcessMarginal μ hT.le hZm
  have hQ : HasScalarWeakEquationWithDrift q a b₀ d.T := by
    apply scalar_stopped_weak_equation_of_expected_tests μ hT.le Y tx hZm l r
      (ae_of_all _ (fun ξ => (hPath ξ).2.1)) a b₀ ha hb₀ (A^2) B
      (fun s _ x => ⟨by rw [abs_of_nonneg (hob (s,x)).1.1]; exact (hob (s,x)).1.2,(hob (s,x)).2⟩)
      hBoundary
    intro φ hφ hk t
    have hh := d.scalar_expected_ito_stop (hT := hT) Y tx S D A B hA hB hTestBound
      (2*R+B*d.T) B (by positivity) hB Q hQx hFields φ hφ hk t
    unfold HasScalarExpectedStoppedTest at hh ⊢
    rw [hh]
    apply integral_congr_ae
    have hν : μ.prod (volume.restrict (Ioc 0 t.val)) ≤ ν :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioc_subset_Ioc_right t.2.2) le_rfl)
    filter_upwards [ae_mono hν hTime,ae_mono hν hNoGraph] with w hw hn
    by_cases h : w.2 ≤ (tx w.1).val
    · let u := scalarTimeClamp d.T hT.le w.2
      have hu : u < tx w.1 := by
        change u.val < _
        rw [hclamp _ (Ioc_subset_Icc_self hw)]
        exact lt_of_le_of_ne h hn
      have hi := (hPath w.1).2.2 u hu
      change (if w.2 ≤ (tx w.1).val then _ else 0) = (if w.2 ≤ (tx w.1).val then
        a (w.2,Y w.1 u)/2*deriv (deriv φ) (Y w.1 u)+b₀ (w.2,Y w.1 u)*deriv φ (Y w.1 u) else 0)
      rw [if_pos h,if_pos h]
      simp only [a,b₀,if_pos hi]
      rfl
    · simp only [if_neg h]
  obtain ⟨p,_,_,_,_,hp'⟩ := scalar_interior_occupation_exists_L2_density q
    (scalarProcessMarginal_continuous μ hT.le hZm) a b₀ ha hb₀ d.T (A^2) B c hT hc
    (Ioo l r) measurableSet_Ioo (fun t _ x => hob (t,x))
    (fun t ht x hx => by simpa only [a,if_pos hx,S,hclamp t (Ioc_subset_Icc_self ht)] using he t ht x hx) hQ
  have hGood : ∀ᵐ t ∂κ, ∀ᵐ ξ ∂μ,
      Z ξ (scalarTimeClamp d.T hT.le t) ∈ Ioo l r → (t,Z ξ (scalarTimeClamp d.T hT.le t)) ∈ E := by
    filter_upwards [hp',hE₀] with t hp' ht
    let q₀ : Measure ℝ := q t
    have hE_t : MeasurableSet {x : ℝ | (t,x) ∈ E} :=
      hE.preimage (measurable_const.prodMk measurable_id)
    have hPair : ∀ᵐ x ∂q₀, x ∈ Ioo l r → (t,x) ∈ E := by
      apply ae_imp_of_ae_restrict
      change ∀ᵐ x ∂(q t : Measure ℝ).restrict (Ioo l r), (t,x) ∈ E
      rw [hp']
      have hI : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo l r → (t,x) ∈ E :=
        ae_imp_of_ae_restrict ht
      have hSupport : ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal (p (t,x))), x ∈ Ioo l r := by
        rw [← hp']
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hSupport,(withDensity_absolutelyContinuous _ _).ae_le hI] with x hx hxi
      exact hxi hx
    rw [show q₀ = μ.map (fun ξ => Z ξ (scalarTimeClamp d.T hT.le t)) from
      scalarProcessMarginal_toMeasure μ hT.le hZm t] at hPair
    have hm : MeasurableSet {x : ℝ | x ∈ Ioo l r → (t,x) ∈ E} :=
      (measurableSet_Ioo : MeasurableSet (Ioo l r)).compl.union hE_t |>.congr (by
        ext x
        simp only [mem_union,mem_compl_iff,mem_setOf_eq,imp_iff_not_or])
    exact (ae_map_iff ((ContinuousMap.measurable_eval _).comp hZm).aemeasurable hm).mp hPair
  have hF : Measurable (fun w : Ω × ℝ => Z w.1 (scalarTimeClamp d.T hT.le w.2)) :=
    heval.measurable.comp ((hZm.comp measurable_fst).prodMk
      ((scalarTimeClamp d.T hT.le).continuous.measurable.comp measurable_snd))
  have hMev : MeasurableSet {w : ℝ × Ω |
      Z w.2 (scalarTimeClamp d.T hT.le w.1) ∈ Ioo l r →
        (w.1,Z w.2 (scalarTimeClamp d.T hT.le w.1)) ∈ E} := by
    let f := hF.comp (measurable_swap (α := ℝ) (β := Ω))
    convert (measurableSet_Ioo.preimage f).compl.union
      (hE.preimage (measurable_fst.prodMk f)) using 1
    ext w
    simp only [mem_setOf_eq,mem_union,mem_compl_iff,mem_preimage,imp_iff_not_or]
    rfl
  have hInter := (Measure.ae_prod_iff_ae_ae hMev).mpr hGood
  have hSwap : ∀ᵐ w : Ω × ℝ ∂ν, Z w.1 (scalarTimeClamp d.T hT.le w.2) ∈ Ioo l r →
      (w.2,Z w.1 (scalarTimeClamp d.T hT.le w.2)) ∈ E :=
    (Measure.measurePreserving_swap (μ := μ) (ν := κ)).quasiMeasurePreserving.ae hInter
  filter_upwards [hSwap,hTime] with w hw ht hs
  let u := scalarTimeClamp d.T hT.le w.2
  have hu : u < tx w.1 := by change u.val < _; rwa [hclamp _ (Ioc_subset_Icc_self ht)]
  have heq : Z w.1 u = X w.1 u := by
    change Y w.1 (min u (tx w.1)) = X w.1 u
    rw [min_eq_left hu.le]
    change X w.1 u+k w.1 = X w.1 u
    rw [hZero w.1 (ht.1.trans hs),add_zero]
  have hm : Z w.1 u ∈ Ioo l r := by
    change Y w.1 (min u (tx w.1)) ∈ Ioo l r
    rw [min_eq_left hu.le]
    exact (hPath w.1).2.2 u hu
  exact heq ▸ hw hm

end LSV.OriginalLSVCoefficientValues
