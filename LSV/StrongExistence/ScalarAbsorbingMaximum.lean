/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarPairCommonStop
import LSV.StrongExistence.ScalarMaximumForwardComparison

/-! Continuation of a scalar maximum after the first exit of either coordinate. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ContDiff Topology
set_option autoImplicit false

namespace LSV

/-- On an event observable at the first stop, extend it to a larger stop.
Observability is expressed by the intersections with the first stop's
sublevel sets. -/
theorem isStoppingTime_extend_on_event
    {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι]
    {ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)}
    {τ σ : Ω → ι} (hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop ι)))
    (hσ : IsStoppingTime ℱ (fun ξ => (σ ξ : WithTop ι))) (hle : ∀ ξ, τ ξ ≤ σ ξ)
    (A : Set Ω) [DecidablePred (· ∈ A)]
    (hA : ∀ t, MeasurableSet[ℱ t] (A ∩ {ξ | τ ξ ≤ t})) :
    IsStoppingTime ℱ (fun ξ => ((if ξ ∈ A then σ ξ else τ ξ) : WithTop ι)) := by
  intro t
  change MeasurableSet[ℱ t] {ξ | ((if ξ ∈ A then σ ξ else τ ξ) : WithTop ι) ≤ ↑t}
  have he : {ξ | ((if ξ ∈ A then σ ξ else τ ξ) : WithTop ι) ≤ ↑t} =
      ((A ∩ {ξ | τ ξ ≤ t}) ∩ {ξ | σ ξ ≤ t}) ∪
        ({ξ | τ ξ ≤ t} \ (A ∩ {ξ | τ ξ ≤ t})) := by
    ext ξ
    by_cases hw : ξ ∈ A
    · simp [hw]
      exact fun h => (hle ξ).trans h
    · simp [hw]
  rw [he]
  have hτ' : MeasurableSet[ℱ t] {ξ | τ ξ ≤ t} := by simpa only [WithTop.coe_le_coe] using hτ t
  have hσ' : MeasurableSet[ℱ t] {ξ | σ ξ ≤ t} := by simpa only [WithTop.coe_le_coe] using hσ t
  exact ((hA t).inter hσ').union (hτ'.diff (hA t))

/-- The state at a common stop can select a continuation on a closed or
Borel subset of the state space. -/
theorem isStoppingTime_extend_on_stopped_state
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {τ σ : Ω → Icc (0 : ℝ) T}
    (hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop (Icc (0 : ℝ) T))))
    (hσ : IsStoppingTime ℱ (fun ξ => (σ ξ : WithTop (Icc (0 : ℝ) T))))
    (hle : ∀ ξ, τ ξ ≤ σ ξ)
    (X : Ω → C(Icc (0 : ℝ) T,ℝ)) (hX : StronglyAdapted ℱ (fun t ξ => X ξ t))
    (l : ℝ) :
    IsStoppingTime ℱ (fun ξ => ((if X ξ (τ ξ)=l then σ ξ else τ ξ) :
      WithTop (Icc (0 : ℝ) T))) := by
  classical
  apply isStoppingTime_extend_on_event hτ hσ hle {ξ | X ξ (τ ξ)=l}
  intro t
  let : Nonempty (Icc (0 : ℝ) T) := ⟨t⟩
  have hS : StronglyAdapted ℱ (fun u ξ => X ξ (min u (τ ξ))) := by
    convert hX.stoppedProcess (fun ξ => (X ξ).continuous) hτ using 1
    funext u ξ
    unfold stoppedProcess
    rw [← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  have he : {ξ | X ξ (τ ξ)=l} ∩ {ξ | τ ξ ≤ t} =
      {ξ | X ξ (min t (τ ξ))=l} ∩ {ξ | τ ξ ≤ t} := by
    ext ξ
    simp only [mem_inter_iff,mem_setOf_eq]
    exact and_congr_left (fun ht => by rw [min_eq_right ht])
  rw [he]
  exact ((hS t).measurable (measurableSet_singleton l)).inter
    (by simpa only [WithTop.coe_le_coe] using hτ t)

/-- Test values for the maximum of the two absorbed paths decompose
into the common-stop maximum and increments of the selected continuations. -/
theorem scalar_absorbing_maximum_test_decomposition
    {ι : Type*} [LinearOrder ι] (X Y : ι → ℝ) (l r : ℝ) (tx ty t : ι)
    (hX : ∀ u, X (min u tx) ∈ Icc l r) (hY : ∀ u, Y (min u ty) ∈ Icc l r)
    (hex : tx < t → X tx=l ∨ X tx=r) (hey : ty < t → Y ty=l ∨ Y ty=r)
    (φ : ℝ → ℝ) :
    let τ := min tx ty
    let ux := if Y τ=l then tx else τ
    let uy := if X τ=l then ty else τ
    φ (max (X (min t tx)) (Y (min t ty))) =
      φ (max (X (min t τ)) (Y (min t τ))) +
        (φ (X (min t ux))-φ (X (min t τ))) +
        (φ (Y (min t uy))-φ (Y (min t τ))) := by
  intro τ ux uy
  have hcase (U V : ι → ℝ) (a b : ι)
      (hV : ∀ u, V (min u b) ∈ Icc l r) (ha : a ≤ b)
      (he : a < t → U a=l ∨ U a=r) :
      φ (max (U (min t a)) (V (min t b))) =
        φ (max (U (min t a)) (V (min t a))) +
          (φ (V (min t (if U a=l then b else a)))-φ (V (min t a))) := by
    by_cases ht : t ≤ a
    · rw [min_eq_left ht,min_eq_left (ht.trans ha)]
      by_cases h : U a=l
      · simp [h,min_eq_left (ht.trans ha)]
      · simp [h,min_eq_left ht]
    have ht' := lt_of_not_ge ht
    have hV₁ := hV t
    have hV₂ := hV a
    rw [min_eq_left ha] at hV₂
    rw [min_eq_right ht'.le]
    rcases he ht' with h | h
    · simp only [h,if_true,max_eq_right hV₁.1,max_eq_right hV₂.1]
      ring
    · rw [h,max_eq_left hV₁.2,max_eq_left hV₂.2]
      by_cases hrl : r=l
      · have hv₁ : V (min t b) = r := le_antisymm hV₁.2 (by simpa only [hrl] using hV₁.1)
        have hv₂ : V a = r := le_antisymm hV₂.2 (by simpa only [hrl] using hV₂.1)
        simp [hrl,hv₁,hv₂]
      · simp [hrl,min_eq_right ht'.le]
  rcases le_total tx ty with h | h
  · have hh := hcase X Y tx ty hY h hex
    dsimp [τ,ux,uy]
    simp only [min_eq_left h,ite_self,sub_self,zero_add,add_zero]
    exact hh
  · have hh := hcase Y X ty tx hX h hey
    dsimp [τ,ux,uy]
    simp only [min_eq_right h,ite_self,sub_self,zero_add,add_zero]
    simpa only [max_comm] using hh

/-- Before either exit the common maximum contributes the whole generator.
After the first exit, the lower endpoint allows the other coordinate to
continue. At the upper endpoint or after both exits the generator is zero. -/
theorem scalar_absorbing_maximum_generator_decomposition
    {ι : Type*} [LinearOrder ι] (X Y : ι → ℝ) (l r : ℝ) (tx ty t : ι)
    (hX : ∀ u, X (min u tx) ∈ Icc l r) (hY : ∀ u, Y (min u ty) ∈ Icc l r)
    (hex : tx < t → X tx=l ∨ X tx=r) (hey : ty < t → Y ty=l ∨ Y ty=r)
    (g : ℝ → ℝ) (hgl : g l=0) (hgr : g r=0) :
    let τ := min tx ty
    let ux := if Y τ=l then tx else τ
    let uy := if X τ=l then ty else τ
    g (max (X (min t tx)) (Y (min t ty))) =
      (if t ≤ τ then g (max (X t) (Y t)) else 0) +
        ((if t ≤ ux then g (X t) else 0)-(if t ≤ τ then g (X t) else 0)) +
        ((if t ≤ uy then g (Y t) else 0)-(if t ≤ τ then g (Y t) else 0)) := by
  intro τ ux uy
  have hcase (U V : ι → ℝ) (a b : ι)
      (hV : ∀ u, V (min u b) ∈ Icc l r) (ha : a ≤ b)
      (he : a < t → U a=l ∨ U a=r) (he' : b < t → V b=l ∨ V b=r) :
      g (max (U (min t a)) (V (min t b))) =
        (if t ≤ a then g (max (U t) (V t)) else 0) +
          ((if t ≤ (if U a=l then b else a) then g (V t) else 0) -
            (if t ≤ a then g (V t) else 0)) := by
    by_cases ht : t ≤ a
    · simp only [ht,min_eq_left ht,min_eq_left (ht.trans ha),if_true]
      have h' : t ≤ (if U a=l then b else a) := by
        split <;> first | exact ht.trans ha | exact ht
      rw [if_pos h',sub_self,add_zero]
    have ht' := lt_of_not_ge ht
    have hV₁ := hV t
    rw [min_eq_right ht'.le]
    rcases he ht' with h | h
    · rw [h,max_eq_right hV₁.1]
      by_cases hb : t ≤ b
      · simp [ht,hb,min_eq_left hb]
      · rcases he' (lt_of_not_ge hb) with hl | hr
        · simp [ht,hb,min_eq_right (lt_of_not_ge hb).le,hl,hgl]
        · simp [ht,hb,min_eq_right (lt_of_not_ge hb).le,hr,hgr]
    · rw [h,max_eq_left hV₁.2,hgr]
      by_cases hrl : r=l
      · by_cases hb : t ≤ b
        · have hv : V t = r := by
            rw [min_eq_left hb] at hV₁
            exact le_antisymm hV₁.2 (by simpa only [hrl] using hV₁.1)
          simp [hrl,ht,hb,hv,hgl]
        · simp [hrl,ht,hb]
      · simp [ht,hrl]
  rcases le_total tx ty with h | h
  · have hh := hcase X Y tx ty hY h hex hey
    dsimp [τ,ux,uy]
    simp only [min_eq_left h,ite_self,sub_self,zero_add,add_zero]
    exact hh
  · have hh := hcase Y X ty tx hX h hey hex
    dsimp [τ,ux,uy]
    simp only [min_eq_right h,ite_self,sub_self,zero_add,add_zero]
    simpa only [max_comm] using hh

section ExpectedTests

variable {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Expected increment of a scalar test before a bounded stopping time. -/
def HasScalarExpectedStoppedTest (X : Ω → C(Icc (0 : ℝ) T,ℝ))
    (τ : Ω → Icc (0 : ℝ) T) (φ : ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (t : Icc (0 : ℝ) T) : Prop :=
  (∫ ξ,φ (X ξ (min t (τ ξ))) ∂μ) - (∫ ξ,φ (X ξ ⟨0,le_rfl,hT⟩) ∂μ) =
    ∫ w : Ω × ℝ, (if w.2 ≤ (τ w.1).val then g (w.2,X w.1 (scalarTimeClamp T hT w.2)) else 0)
      ∂μ.prod (volume.restrict (Ioc 0 t.val))

/-- The expected test identity for the maximum of the two individually
absorbed paths follows from the common-stop identity and four scalar
stopped identities. The continuations only require stops selected
using the state at the common stop. -/
theorem scalar_absorbing_maximum_expected_test
    (X Y : Ω → C(Icc (0 : ℝ) T,ℝ)) (hX : Measurable X) (hY : Measurable Y)
    (tx ty : Ω → Icc (0 : ℝ) T) (htx : Measurable tx) (hty : Measurable ty)
    (l r : ℝ)
    (hpath : ∀ᵐ ξ ∂μ, (∀ t, X ξ (min t (tx ξ)) ∈ Icc l r ∧ Y ξ (min t (ty ξ)) ∈ Icc l r) ∧
      ((tx ξ).val < T → X ξ (tx ξ)=l ∨ X ξ (tx ξ)=r) ∧
      ((ty ξ).val < T → Y ξ (ty ξ)=l ∨ Y ξ (ty ξ)=r))
    (φ : ℝ → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (g : ℝ × ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C)
    (hgl : ∀ t, g (t,l)=0) (hgr : ∀ t, g (t,r)=0)
    (t : Icc (0 : ℝ) T) :
    let τ := fun ξ => min (tx ξ) (ty ξ)
    let ux := fun ξ => if Y ξ (τ ξ)=l then tx ξ else τ ξ
    let uy := fun ξ => if X ξ (τ ξ)=l then ty ξ else τ ξ
    let Z := scalarMaximumPath X Y
    HasScalarExpectedStoppedTest hT μ Z τ φ g t →
    HasScalarExpectedStoppedTest hT μ X ux φ g t →
    HasScalarExpectedStoppedTest hT μ X τ φ g t →
    HasScalarExpectedStoppedTest hT μ Y uy φ g t →
    HasScalarExpectedStoppedTest hT μ Y τ φ g t →
    (∫ ξ,φ (max (X ξ (min t (tx ξ))) (Y ξ (min t (ty ξ)))) ∂μ) -
      (∫ ξ,φ (max (X ξ ⟨0,le_rfl,hT⟩) (Y ξ ⟨0,le_rfl,hT⟩)) ∂μ) =
      ∫ w : Ω × ℝ, g (w.2,max (X w.1 (min (scalarTimeClamp T hT w.2) (tx w.1)))
        (Y w.1 (min (scalarTimeClamp T hT w.2) (ty w.1))))
        ∂μ.prod (volume.restrict (Ioc 0 t.val)) := by
  intro τ ux uy Z hZ hXu hXτ hYu hYτ
  let ν := μ.prod (volume.restrict (Ioc 0 t.val))
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  have heval : Continuous (Function.uncurry (fun (f : C(Icc (0 : ℝ) T,ℝ)) (u : Icc (0 : ℝ) T) => f u)) :=
    continuous_eval
  have hevm (Q : Ω → C(Icc (0 : ℝ) T,ℝ)) (hQ : Measurable Q)
      (u : Ω → Icc (0 : ℝ) T) (hu : Measurable u) : Measurable (fun ξ => Q ξ (u ξ)) :=
    heval.measurable.comp (hQ.prodMk hu)
  have hZm : Measurable Z := scalarMaximumPath_measurable hX hY
  have hτm : Measurable τ := htx.min hty
  have hux : Measurable ux := htx.ite
    (measurableSet_eq_fun (hevm Y hY τ hτm) measurable_const) hτm
  have huy : Measurable uy := hty.ite
    (measurableSet_eq_fun (hevm X hX τ hτm) measurable_const) hτm
  let H := fun (Q : Ω → C(Icc (0 : ℝ) T,ℝ)) (u : Ω → Icc (0 : ℝ) T) ξ => φ (Q ξ (min t (u ξ)))
  have hH (Q : Ω → C(Icc (0 : ℝ) T,ℝ)) (hQ : Measurable Q)
      (u : Ω → Icc (0 : ℝ) T) (hu : Measurable u) : Integrable (H Q u) μ := by
    obtain ⟨K,hK⟩ := hφ.bounded_above_of_compact_support hφc
    exact (integrable_const K).mono'
      (hφ.measurable.comp (hevm Q hQ _ (measurable_const.min hu))).aestronglyMeasurable
      (ae_of_all _ (fun ξ => hK (Q ξ (min t (u ξ)))))
  let J := fun (Q : Ω → C(Icc (0 : ℝ) T,ℝ)) (u : Ω → Icc (0 : ℝ) T) (w : Ω × ℝ) =>
    if w.2 ≤ (u w.1).val then g (w.2,Q w.1 (scalarTimeClamp T hT w.2)) else 0
  have hJ (Q : Ω → C(Icc (0 : ℝ) T,ℝ)) (hQ : Measurable Q)
      (u : Ω → Icc (0 : ℝ) T) (hu : Measurable u) : Integrable (J Q u) ν := by
    have hm : Measurable (J Q u) :=
      (hg.comp (measurable_snd.prodMk (heval.measurable.comp ((hQ.comp measurable_fst).prodMk
        (((scalarTimeClamp T hT).continuous.measurable).comp measurable_snd))))).ite
        (measurableSet_le measurable_snd (measurable_subtype_coe.comp (hu.comp measurable_fst))) measurable_const
    refine (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ (fun w => ?_))
    have hC₀ := (norm_nonneg _).trans (hC (0,0))
    dsimp only [J]
    split
    · exact hC _
    · simpa only [norm_zero] using hC₀
  have hState :
      (∫ ξ,φ (max (X ξ (min t (tx ξ))) (Y ξ (min t (ty ξ)))) ∂μ) =
        (∫ ξ,H Z τ ξ ∂μ) + ((∫ ξ,H X ux ξ ∂μ)-(∫ ξ,H X τ ξ ∂μ)) +
        ((∫ ξ,H Y uy ξ ∂μ)-(∫ ξ,H Y τ ξ ∂μ)) := by
    have hiX : Integrable (fun ξ => H X ux ξ-H X τ ξ) μ := (hH X hX ux hux).sub (hH X hX τ hτm)
    have hiY : Integrable (fun ξ => H Y uy ξ-H Y τ ξ) μ := (hH Y hY uy huy).sub (hH Y hY τ hτm)
    have hiZX : Integrable (fun ξ => H Z τ ξ+(H X ux ξ-H X τ ξ)) μ := (hH Z hZm τ hτm).add hiX
    rw [← integral_sub (hH X hX ux hux) (hH X hX τ hτm),
      ← integral_sub (hH Y hY uy huy) (hH Y hY τ hτm),
      ← integral_add (hH Z hZm τ hτm) hiX,← integral_add hiZX hiY]
    apply integral_congr_ae
    filter_upwards [hpath] with ξ hξ
    exact scalar_absorbing_maximum_test_decomposition (X ξ) (Y ξ) l r (tx ξ) (ty ξ) t
      (fun u => (hξ.1 u).1) (fun u => (hξ.1 u).2)
      (fun ht => hξ.2.1 ((show (tx ξ).val < t.val from ht).trans_le t.2.2))
      (fun ht => hξ.2.2 ((show (ty ξ).val < t.val from ht).trans_le t.2.2)) φ
  have hGen :
      (∫ w : Ω × ℝ,g (w.2,max (X w.1 (min (scalarTimeClamp T hT w.2) (tx w.1)))
        (Y w.1 (min (scalarTimeClamp T hT w.2) (ty w.1)))) ∂ν) =
        (∫ w,J Z τ w ∂ν) + ((∫ w,J X ux w ∂ν)-(∫ w,J X τ w ∂ν)) +
        ((∫ w,J Y uy w ∂ν)-(∫ w,J Y τ w ∂ν)) := by
    have hiX : Integrable (fun ξ => J X ux ξ-J X τ ξ) ν := (hJ X hX ux hux).sub (hJ X hX τ hτm)
    have hiY : Integrable (fun ξ => J Y uy ξ-J Y τ ξ) ν := (hJ Y hY uy huy).sub (hJ Y hY τ hτm)
    have hiZX : Integrable (fun ξ => J Z τ ξ+(J X ux ξ-J X τ ξ)) ν := (hJ Z hZm τ hτm).add hiX
    rw [← integral_sub (hJ X hX ux hux) (hJ X hX τ hτm),
      ← integral_sub (hJ Y hY uy huy) (hJ Y hY τ hτm),
      ← integral_add (hJ Z hZm τ hτm) hiX,← integral_add hiZX hiY]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpath,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc (a := 0) (b := t.val)))] with w hw hwt
    let u := scalarTimeClamp T hT w.2
    have hu : u.val = w.2 := scalarTimeClamp_value T hT w.2 ⟨hwt.1.le,hwt.2.trans t.2.2⟩
    have hh := scalar_absorbing_maximum_generator_decomposition (X w.1) (Y w.1) l r (tx w.1) (ty w.1)
      u (fun v => (hw.1 v).1) (fun v => (hw.1 v).2)
      (fun ht => hw.2.1 ((show (tx w.1).val < u.val from ht).trans_le u.2.2))
      (fun ht => hw.2.2 ((show (ty w.1).val < u.val from ht).trans_le u.2.2))
      (fun x => g (w.2,x)) (hgl w.2) (hgr w.2)
    have hle (s : Icc (0 : ℝ) T) : w.2 ≤ s.val ↔ u ≤ s := by
      change w.2 ≤ s.val ↔ u.val ≤ s.val
      rw [hu]
    change g (w.2,max (X w.1 (min u (tx w.1))) (Y w.1 (min u (ty w.1)))) =
      (if w.2 ≤ (τ w.1).val then g (w.2,max (X w.1 u) (Y w.1 u)) else 0) +
        ((if w.2 ≤ (ux w.1).val then g (w.2,X w.1 u) else 0) -
          (if w.2 ≤ (τ w.1).val then g (w.2,X w.1 u) else 0)) +
        ((if w.2 ≤ (uy w.1).val then g (w.2,Y w.1 u) else 0) -
          (if w.2 ≤ (τ w.1).val then g (w.2,Y w.1 u) else 0))
    simpa only [hle] using hh
  change (∫ ξ,H Z τ ξ ∂μ) - (∫ ξ,φ (Z ξ t₀) ∂μ) = ∫ w,J Z τ w ∂ν at hZ
  change (∫ ξ,H X ux ξ ∂μ) - (∫ ξ,φ (X ξ t₀) ∂μ) = ∫ w,J X ux w ∂ν at hXu
  change (∫ ξ,H X τ ξ ∂μ) - (∫ ξ,φ (X ξ t₀) ∂μ) = ∫ w,J X τ w ∂ν at hXτ
  change (∫ ξ,H Y uy ξ ∂μ) - (∫ ξ,φ (Y ξ t₀) ∂μ) = ∫ w,J Y uy w ∂ν at hYu
  change (∫ ξ,H Y τ ξ ∂μ) - (∫ ξ,φ (Y ξ t₀) ∂μ) = ∫ w,J Y τ w ∂ν at hYτ
  rw [hState,hGen]
  change _ - (∫ ξ,φ (Z ξ t₀) ∂μ) = _
  linarith only [hZ,hXu,hXτ,hYu,hYτ]

end ExpectedTests

end LSV
