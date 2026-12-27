/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarAbsorbingForwardUniqueness
import LSV.StrongExistence.ScalarAbsorbingMaximum
import LSV.ScalarNaturalPathFiltration

/-! Continuity turns equality of the absorbed marginals and the maximum
marginals into pathwise indistinguishability up to the common exit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ContDiff Topology Interval
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV

/-- A test identity integrated over probability and time is the forward
equation of the marginal curve of the same paths. -/
theorem scalar_weak_equation_of_expected_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 ≤ T)
    (X : Ω → C(Icc (0 : ℝ) T,ℝ)) (hX : Measurable X)
    (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (A B : ℝ) (hAB : ∀ t ∈ Icc 0 T, ∀ x, |a (t,x)| ≤ A ∧ |b (t,x)| ≤ B) :
    let G := fun (φ : ℝ → ℝ) (z : ℝ × ℝ) => a z/2*deriv (deriv φ) z.2+b z*deriv φ z.2
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t : Icc (0 : ℝ) T,
      (∫ ξ,φ (X ξ t) ∂μ) - (∫ ξ,φ (X ξ ⟨0,le_rfl,hT⟩) ∂μ) =
        ∫ w : Ω × ℝ,G φ (w.2,X w.1 (scalarTimeClamp T hT w.2))
          ∂μ.prod (volume.restrict (Ioc 0 t.val))) →
    HasScalarWeakEquationWithDrift (scalarProcessMarginal μ hT hX) a b T := by
  intro G htest φ hφ hk t ht
  let s : Icc (0 : ℝ) T := ⟨t,ht⟩
  let ν := μ.prod (volume.restrict (Ioc 0 t))
  let Z := fun w : Ω × ℝ => G φ (w.2,X w.1 (scalarTimeClamp T hT w.2))
  have hd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hdd : Continuous (deriv (deriv φ)) :=
    (ContDiff.deriv' (n := 1) hφ₂).continuous_deriv (by norm_num)
  have hG : Measurable (G φ) :=
    ((ha.div_const 2).mul (hdd.measurable.comp measurable_snd)).add
      (hb.mul (hd.measurable.comp measurable_snd))
  have heval : Continuous (Function.uncurry (fun (f : C(Icc (0 : ℝ) T,ℝ))
      (u : Icc (0 : ℝ) T) => f u)) := continuous_eval
  have hm : Measurable Z := hG.comp (measurable_snd.prodMk
    (heval.measurable.comp ((hX.comp measurable_fst).prodMk
      ((scalarTimeClamp T hT).continuous.measurable.comp measurable_snd))))
  obtain ⟨C,hC⟩ := hd.bounded_above_of_compact_support hk.deriv
  obtain ⟨D,hD⟩ := hdd.bounded_above_of_compact_support hk.deriv.deriv
  have hi : Integrable Z ν := by
    refine (integrable_const (A*D/2+B*C)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc)] with w hw
    let x := X w.1 (scalarTimeClamp T hT w.2)
    obtain ⟨ha',hb'⟩ := hAB w.2 ⟨hw.1.le,hw.2.trans ht.2⟩ x
    change ‖a (w.2,x)/2*deriv (deriv φ) x+b (w.2,x)*deriv φ x‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_div,Real.norm_eq_abs,Real.norm_eq_abs]
    have h₁ := mul_le_mul (div_le_div_of_nonneg_right ha' (by norm_num : (0 : ℝ) ≤ 2))
      (hD x) (norm_nonneg _) (div_nonneg ((abs_nonneg _).trans ha') (by norm_num))
    have h₂ := mul_le_mul (by simpa only [Real.norm_eq_abs] using hb' : ‖b (w.2,x)‖ ≤ B)
      (hC x) (norm_nonneg _) ((abs_nonneg _).trans hb')
    norm_num
    simp only [Real.norm_eq_abs] at h₁ h₂
    linarith only [h₁,h₂]
  have hmap (r : ℝ) (f : ℝ → ℝ) (hf : StronglyMeasurable f) :
      (∫ x,f x ∂(scalarProcessMarginal μ hT hX r : Measure ℝ)) =
        ∫ ξ,f (X ξ (scalarTimeClamp T hT r)) ∂μ := by
    rw [scalarProcessMarginal_toMeasure]
    exact integral_map_of_stronglyMeasurable ((ContinuousMap.measurable_eval _).comp hX) hf
  have hs : scalarTimeClamp T hT t = s := Subtype.ext (scalarTimeClamp_value T hT t ht)
  have hzero : scalarTimeClamp T hT 0 = (⟨0,le_rfl,hT⟩ : Icc (0 : ℝ) T) :=
    Subtype.ext (scalarTimeClamp_value T hT 0 ⟨le_rfl,hT⟩)
  rw [hmap t φ hφ.continuous.stronglyMeasurable,hmap 0 φ hφ.continuous.stronglyMeasurable,
    hs,hzero,← sub_eq_iff_eq_add',htest φ hφ hk s,intervalIntegral.integral_of_le ht.1,
    integral_prod_symm Z hi]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  exact (hmap r (fun x => G φ (r,x))
    (hG.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable).symm

/-- The expected test equations before exit yield the forward equation
of the absorbed scalar path. The endpoint coefficients are zero. -/
theorem scalar_stopped_weak_equation_of_expected_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 ≤ T)
    (P : Ω → C(Icc (0 : ℝ) T,ℝ)) (u : Ω → Icc (0 : ℝ) T)
    (hP : Measurable (fun ξ => scalarStoppedPath (u ξ) (P ξ)))
    (l r : ℝ)
    (hEndP : ∀ᵐ ξ ∂μ, (u ξ).val < T → P ξ (u ξ)=l ∨ P ξ (u ξ)=r)
    (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (A B : ℝ) (hAB : ∀ t ∈ Icc 0 T, ∀ x, |a (t,x)| ≤ A ∧ |b (t,x)| ≤ B)
    (hEnd : ∀ s, a (s,l)=0 ∧ a (s,r)=0 ∧ b (s,l)=0 ∧ b (s,r)=0)
    (hTest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t,
      HasScalarExpectedStoppedTest hT μ P u φ
        (fun z => a z/2*deriv (deriv φ) z.2+b z*deriv φ z.2) t) :
    HasScalarWeakEquationWithDrift (scalarProcessMarginal μ hT hP) a b T := by
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  let G := fun (φ : ℝ → ℝ) (z : ℝ × ℝ) => a z/2*deriv (deriv φ) z.2+b z*deriv φ z.2
  have hZero (φ : ℝ → ℝ) (s : ℝ) : G φ (s,l)=0 ∧ G φ (s,r)=0 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hEnd s
    simp [G,h₁,h₂,h₃,h₄]
  apply scalar_weak_equation_of_expected_tests μ hT _ hP a b ha hb A B hAB
  intro φ hφ hk t
  have hh := hTest φ hφ hk t
  unfold HasScalarExpectedStoppedTest at hh
  change (∫ ξ,φ (P ξ (min t (u ξ))) ∂μ) - (∫ ξ,φ (P ξ (min t₀ (u ξ))) ∂μ) = _
  have hMin (ξ : Ω) : min t₀ (u ξ) = t₀ := min_eq_left (u ξ).2.1
  simp_rw [hMin]
  rw [hh]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hEndP,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := 0) (b := t.val)))] with w hw ht
  let s := scalarTimeClamp T hT w.2
  have hs : s.val = w.2 := scalarTimeClamp_value T hT w.2 ⟨ht.1.le,ht.2.trans t.2.2⟩
  change (if w.2 ≤ (u w.1).val then G φ (w.2,P w.1 s) else 0) =
    G φ (w.2,P w.1 (min s (u w.1)))
  by_cases h : w.2 ≤ (u w.1).val
  · have h' : s ≤ u w.1 := by change s.val ≤ _; rwa [hs]
    rw [if_pos h,min_eq_left h']
  · have h' := lt_of_not_ge h
    rw [if_neg h,min_eq_right (show u w.1 ≤ s from h'.le.trans_eq hs.symm)]
    rcases hw (h'.trans_le (ht.2.trans t.2.2)) with hl | hr
    · rw [hl,(hZero φ w.2).1]
    · rw [hr,(hZero φ w.2).2]

/-- The expected test identities for two absorbed solutions and their
maximum imply equality of the absorbed paths. Returning entire
absorbed paths also gives equality at the first exit by continuity. -/
theorem scalar_absorbed_paths_ae_eq_of_forward_equations
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 < T)
    (X Y : Ω → C(Icc (0 : ℝ) T,ℝ)) (hX : Measurable X) (hY : Measurable Y)
    (l r : ℝ) (hlr : l ≤ r)
    (hpath : ∀ᵐ ξ ∂μ, ∀ t, X ξ t ∈ Icc l r ∧ Y ξ t ∈ Icc l r)
    (hinit : ∀ᵐ ξ ∂μ, X ξ ⟨0,le_rfl,hT.le⟩ = Y ξ ⟨0,le_rfl,hT.le⟩)
    (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (A B c : ℝ) (hc : 0 < c)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc 0 A ∧ |b (t,x)| ≤ B)
    (hcJ : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo l r, c ≤ a (t,x))
    (hae : ∀ t, a (t,l)=0 ∧ a (t,r)=0 ∧ b (t,l)=0 ∧ b (t,r)=0)
    (hx : HasScalarWeakEquationWithDrift (scalarProcessMarginal μ hT.le hX) a b T)
    (hy : HasScalarWeakEquationWithDrift (scalarProcessMarginal μ hT.le hY) a b T)
    (hz : HasScalarWeakEquationWithDrift
      (scalarProcessMarginal μ hT.le (scalarMaximumPath_measurable hX hY)) a b T) :
    X =ᵐ[μ] Y := by
  let Z := scalarMaximumPath X Y
  let hZ : Measurable Z := scalarMaximumPath_measurable hX hY
  have hclamp (t : Icc (0 : ℝ) T) : scalarTimeClamp T hT.le t.1 = t :=
    Subtype.ext (scalarTimeClamp_value T hT.le t.1 t.2)
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT.le⟩
  have hs (P : Ω → C(Icc (0 : ℝ) T,ℝ)) (hP : Measurable P)
      (h : ∀ᵐ ξ ∂μ, ∀ t, P ξ t ∈ Icc l r) (u : ℝ) (_ : u ∈ Icc 0 T) :
      ∀ᵐ x ∂(scalarProcessMarginal μ hT.le hP u : Measure ℝ), x ∈ Icc l r := by
    rw [scalarProcessMarginal_toMeasure]
    have hm : Measurable (fun ξ => P ξ (scalarTimeClamp T hT.le u)) :=
      (ContinuousMap.measurable_eval _).comp hP
    exact (ae_map_iff hm.aemeasurable (measurableSet_Icc : MeasurableSet (Icc l r))).mpr
      (h.mono (fun _ hw => hw _))
  have hsX := hs X hX (hpath.mono (fun _ hw t => (hw t).1))
  have hsY := hs Y hY (hpath.mono (fun _ hw t => (hw t).2))
  have hsZ := hs Z hZ (hpath.mono (fun _ hw t => ⟨(hw t).1.1.trans (le_max_left _ _),
    max_le (hw t).1.2 (hw t).2.2⟩))
  have h0 (P : Ω → C(Icc (0 : ℝ) T,ℝ)) (hP : Measurable P)
      (h : ∀ᵐ ξ ∂μ, P ξ t₀ = Z ξ t₀) :
      scalarProcessMarginal μ hT.le hP 0 = scalarProcessMarginal μ hT.le hZ 0 := by
    apply ProbabilityMeasure.toMeasure_injective
    change (scalarProcessMarginal μ hT.le hP t₀.val : Measure ℝ) =
      (scalarProcessMarginal μ hT.le hZ t₀.val : Measure ℝ)
    rw [scalarProcessMarginal_toMeasure,scalarProcessMarginal_toMeasure,hclamp t₀]
    exact Measure.map_congr h
  have hL (P : Ω → C(Icc (0 : ℝ) T,ℝ)) (hP : Measurable P)
      (h : ∀ᵐ ξ ∂μ, P ξ t₀ = Z ξ t₀)
      (hS : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(scalarProcessMarginal μ hT.le hP t : Measure ℝ), x ∈ Icc l r)
      (hE : HasScalarWeakEquationWithDrift (scalarProcessMarginal μ hT.le hP) a b T)
      (t : Icc (0 : ℝ) T) :
      μ.map (fun ξ => P ξ t) = μ.map (fun ξ => Z ξ t) := by
    have hl := scalar_absorbing_forward_laws_equal _ _
      (scalarProcessMarginal_continuous μ hT.le hP) (scalarProcessMarginal_continuous μ hT.le hZ)
      a b ha hb T l r A B c hT hlr hc hS hsZ hAB hcJ hae hE hz (h0 P hP h) t.val t.2
    have hh := congrArg (fun q : ProbabilityMeasure ℝ => (q : Measure ℝ)) hl
    rwa [scalarProcessMarginal_toMeasure,scalarProcessMarginal_toMeasure,hclamp t] at hh
  apply continuous_paths_ae_eq_of_maximum_marginals μ X Y
  · intro t
    exact ⟨((ContinuousMap.measurable_eval t).comp hX).aemeasurable,
      ((ContinuousMap.measurable_eval t).comp hZ).aemeasurable,
      hL X hX (hinit.mono (fun _ h => (max_eq_left h.ge).symm)) hsX hx t⟩
  · intro t
    exact ⟨((ContinuousMap.measurable_eval t).comp hY).aemeasurable,
      ((ContinuousMap.measurable_eval t).comp hZ).aemeasurable,
      hL Y hY (hinit.mono (fun _ h => (max_eq_right h.le).symm)) hsY hy t⟩

section StoppedTests

variable {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 < T)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- At the first exit of either trajectory, equality follows from the
expected test identities of the common maximum and the two scalar
processes stopped at their exits or earlier. -/
theorem scalar_paths_ae_eq_until_common_exit_of_stopped_tests
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X Y : Ω → C(Icc (0 : ℝ) T,ℝ))
    (hX : StronglyAdapted ℱ (fun t ξ => X ξ t)) (hY : StronglyAdapted ℱ (fun t ξ => Y ξ t))
    (tx ty : Ω → Icc (0 : ℝ) T)
    (htx : IsStoppingTime ℱ (fun ξ => (tx ξ : WithTop (Icc (0 : ℝ) T))))
    (hty : IsStoppingTime ℱ (fun ξ => (ty ξ : WithTop (Icc (0 : ℝ) T))))
    (htxm : Measurable tx) (htym : Measurable ty)
    (l r : ℝ) (hlr : l ≤ r)
    (hpath : ∀ᵐ ξ ∂μ, (∀ t, X ξ (min t (tx ξ)) ∈ Icc l r ∧ Y ξ (min t (ty ξ)) ∈ Icc l r) ∧
      ((tx ξ).val < T → X ξ (tx ξ)=l ∨ X ξ (tx ξ)=r) ∧
      ((ty ξ).val < T → Y ξ (ty ξ)=l ∨ Y ξ (ty ξ)=r))
    (hinit : ∀ᵐ ξ ∂μ, X ξ ⟨0,le_rfl,hT.le⟩ = Y ξ ⟨0,le_rfl,hT.le⟩)
    (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (A B c : ℝ) (hc : 0 < c)
    (hAB : ∀ z, a z ∈ Icc 0 A ∧ |b z| ≤ B)
    (hcJ : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo l r, c ≤ a (t,x))
    (hae : ∀ t, a (t,l)=0 ∧ a (t,r)=0 ∧ b (t,l)=0 ∧ b (t,r)=0) :
    let τ := fun ξ => min (tx ξ) (ty ξ)
    let G := fun (φ : ℝ → ℝ) (z : ℝ × ℝ) => a z/2*deriv (deriv φ) z.2+b z*deriv φ z.2
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t,
      HasScalarExpectedStoppedTest hT.le μ (scalarMaximumPath X Y) τ φ (G φ) t) →
    (∀ (u : Ω → Icc (0 : ℝ) T), IsStoppingTime ℱ (fun ξ => (u ξ : WithTop (Icc (0 : ℝ) T))) →
      (∀ ξ, u ξ ≤ tx ξ) →
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t,
        HasScalarExpectedStoppedTest hT.le μ X u φ (G φ) t) →
    (∀ (u : Ω → Icc (0 : ℝ) T), IsStoppingTime ℱ (fun ξ => (u ξ : WithTop (Icc (0 : ℝ) T))) →
      (∀ ξ, u ξ ≤ ty ξ) →
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t,
        HasScalarExpectedStoppedTest hT.le μ Y u φ (G φ) t) →
    ∀ᵐ ξ ∂μ, ∀ t, X ξ (min t (τ ξ)) = Y ξ (min t (τ ξ)) := by
  intro τ G hm hx hy
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT.le⟩
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2
    (fun t => ((hX t).mono (ℱ.le t)).measurable)
  have hYm : Measurable Y := ContinuousMap.measurable_iff_eval.2
    (fun t => ((hY t).mono (ℱ.le t)).measurable)
  let U := fun ξ => scalarStoppedPath (tx ξ) (X ξ)
  let V := fun ξ => scalarStoppedPath (ty ξ) (Y ξ)
  have heval : Continuous (Function.uncurry (fun (f : C(Icc (0 : ℝ) T,ℝ))
      (s : Icc (0 : ℝ) T) => f s)) := continuous_eval
  have hUm : Measurable U := ContinuousMap.measurable_iff_eval.2 (fun t =>
    heval.measurable.comp (hXm.prodMk (measurable_const.min htxm)))
  have hVm : Measurable V := ContinuousMap.measurable_iff_eval.2 (fun t =>
    heval.measurable.comp (hYm.prodMk (measurable_const.min htym)))
  have hEnd (φ : ℝ → ℝ) (s : ℝ) : G φ (s,l)=0 ∧ G φ (s,r)=0 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hae s
    simp [G,h₁,h₂,h₃,h₄]
  have hAbs (t : ℝ) (_ : t ∈ Icc 0 T) (x : ℝ) : |a (t,x)| ≤ A ∧ |b (t,x)| ≤ B :=
    ⟨by rw [abs_of_nonneg (hAB (t,x)).1.1]; exact (hAB (t,x)).1.2,(hAB (t,x)).2⟩
  have hU := scalar_stopped_weak_equation_of_expected_tests μ hT.le X tx hUm l r
    (hpath.mono (fun _ hw => hw.2.1)) a b ha hb A B hAbs hae (hx tx htx (fun _ => le_rfl))
  have hV := scalar_stopped_weak_equation_of_expected_tests μ hT.le Y ty hVm l r
    (hpath.mono (fun _ hw => hw.2.2)) a b ha hb A B hAbs hae (hy ty hty (fun _ => le_rfl))
  have hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop (Icc (0 : ℝ) T))) := by
    simpa only [τ,WithTop.coe_min] using htx.min hty
  let ux := fun ξ => if Y ξ (τ ξ)=l then tx ξ else τ ξ
  let uy := fun ξ => if X ξ (τ ξ)=l then ty ξ else τ ξ
  have hux : IsStoppingTime ℱ (fun ξ => (ux ξ : WithTop (Icc (0 : ℝ) T))) := by
    simpa only [ux,apply_ite (fun x : Icc (0 : ℝ) T => (x : WithTop (Icc (0 : ℝ) T)))] using
      isStoppingTime_extend_on_stopped_state hτ htx (fun _ => min_le_left _ _) Y hY l
  have huy : IsStoppingTime ℱ (fun ξ => (uy ξ : WithTop (Icc (0 : ℝ) T))) := by
    simpa only [uy,apply_ite (fun x : Icc (0 : ℝ) T => (x : WithTop (Icc (0 : ℝ) T)))] using
      isStoppingTime_extend_on_stopped_state hτ hty (fun _ => min_le_right _ _) X hX l
  have hZ : HasScalarWeakEquationWithDrift
      (scalarProcessMarginal μ hT.le (scalarMaximumPath_measurable hUm hVm)) a b T := by
    apply scalar_weak_equation_of_expected_tests μ hT.le _ (scalarMaximumPath_measurable hUm hVm)
      a b ha hb A B (fun t _ x => ⟨by rw [abs_of_nonneg (hAB (t,x)).1.1]; exact (hAB (t,x)).1.2,(hAB (t,x)).2⟩)
    intro φ hφ hφc t
    have hd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have hdd : Continuous (deriv (deriv φ)) :=
      (ContDiff.deriv' (n := 1) hφ₂).continuous_deriv (by norm_num)
    have hG : Measurable (G φ) :=
      ((ha.div_const 2).mul (hdd.measurable.comp measurable_snd)).add
        (hb.mul (hd.measurable.comp measurable_snd))
    obtain ⟨C,hC⟩ := hd.bounded_above_of_compact_support hφc.deriv
    obtain ⟨D,hD⟩ := hdd.bounded_above_of_compact_support hφc.deriv.deriv
    have hGb (z : ℝ × ℝ) : ‖G φ z‖ ≤ A*D/2+B*C := by
      obtain ⟨ha',hb'⟩ := hAB z
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (div_nonneg ha'.1 (by norm_num))]
      have h₁ := mul_le_mul (div_le_div_of_nonneg_right ha'.2 (by norm_num : (0 : ℝ) ≤ 2))
        (hD z.2) (norm_nonneg _) (div_nonneg (ha'.1.trans ha'.2) (by norm_num))
      have h₂ := mul_le_mul (by simpa only [Real.norm_eq_abs] using hb' : ‖b z‖ ≤ B)
        (hC z.2) (norm_nonneg _) ((abs_nonneg _).trans hb')
      linarith only [h₁,h₂]
    have htest := scalar_absorbing_maximum_expected_test hT.le μ X Y hXm hYm tx ty htxm htym
      l r hpath φ hφ.continuous hφc (G φ) hG (A*D/2+B*C) hGb
      (fun s => (hEnd φ s).1) (fun s => (hEnd φ s).2) t
      (hm φ hφ hφc t)
      (hx ux hux (fun ξ => by dsimp only [ux]; split <;> first | exact le_rfl | exact min_le_left _ _)
        φ hφ hφc t)
      (hx τ hτ (fun _ => min_le_left _ _) φ hφ hφc t)
      (hy uy huy (fun ξ => by dsimp only [uy]; split <;> first | exact le_rfl | exact min_le_right _ _)
        φ hφ hφc t)
      (hy τ hτ (fun _ => min_le_right _ _) φ hφ hφc t)
    change (∫ ξ,φ (max (X ξ (min t (tx ξ))) (Y ξ (min t (ty ξ)))) ∂μ) -
      (∫ ξ,φ (max (X ξ (min t₀ (tx ξ))) (Y ξ (min t₀ (ty ξ)))) ∂μ) = _
    have hMinX (ξ : Ω) : min t₀ (tx ξ) = t₀ := min_eq_left (tx ξ).2.1
    have hMinY (ξ : Ω) : min t₀ (ty ξ) = t₀ := min_eq_left (ty ξ).2.1
    simp_rw [hMinX,hMinY]
    exact htest
  have hEq := scalar_absorbed_paths_ae_eq_of_forward_equations μ hT U V hUm hVm l r hlr
    (hpath.mono (fun _ hw => hw.1))
    (hinit.mono (fun ξ hξ => by
      change X ξ (min t₀ (tx ξ)) = Y ξ (min t₀ (ty ξ))
      rwa [min_eq_left (show t₀ ≤ tx ξ from (tx ξ).2.1),
        min_eq_left (show t₀ ≤ ty ξ from (ty ξ).2.1)]))
    a b ha hb A B c hc (fun t _ x => hAB (t,x)) hcJ hae hU hV hZ
  filter_upwards [hEq] with ξ hξ t
  have hh := congrArg (fun p : C(Icc (0 : ℝ) T,ℝ) => p (min t (τ ξ))) hξ
  change X ξ (min (min t (τ ξ)) (tx ξ)) = Y ξ (min (min t (τ ξ)) (ty ξ)) at hh
  rwa [min_eq_left ((min_le_right _ _).trans (min_le_left (tx ξ) (ty ξ))),
    min_eq_left ((min_le_right _ _).trans (min_le_right (tx ξ) (ty ξ)))] at hh

end StoppedTests

end LSV
