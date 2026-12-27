/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.Instances.ZMultiples
import Foundations.Probability.VectorPathConditionalCoupling

/-! A measurable, nonanticipating lift with the initial representative in
one fundamental interval. -/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

noncomputable section

namespace LSV

variable {T L : ℝ} (hT : 0 < T) [Fact (0 < L)]

/-- A real path projected to the circle of circumference `L`. -/
def circlePathProjection (F : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, AddCircle L) :=
  (⟨fun x => (x : AddCircle L),AddCircle.continuous_mk' L⟩ :
    C(ℝ, AddCircle L)).comp F

omit [Fact (0 < L)] in
theorem circlePathProjection_measurable :
    Measurable (circlePathProjection (T := T) (L := L)) :=
  ContinuousMap.measurable_iff_eval.2 (fun t =>
    (AddCircle.continuous_mk' L).measurable.comp (ContinuousMap.measurable_eval t))

private theorem exists_circlePathLift (γ : C(Icc (0 : ℝ) T, AddCircle L)) :
    ∃ F : C(Icc (0 : ℝ) T, ℝ), circlePathProjection F = γ ∧
      F ⟨0,le_rfl,hT.le⟩ ∈ Ico 0 L := by
  let e := iccHomeoI 0 T hT
  let Γ := γ.comp ⟨e.symm,e.symm.continuous⟩
  let w := ((AddCircle.equivIco L 0) (Γ 0) : ℝ)
  have he : Γ 0 = (w : AddCircle L) := AddCircle.coe_equivIco.symm
  obtain ⟨P,hP,h₀⟩ := (AddCircle.isCoveringMap_coe L).exists_path_lifts Γ w he
  let F := P.comp ⟨e,e.continuous⟩
  refine ⟨F,?_,?_⟩
  · ext t : 1
    change (P (e t) : AddCircle L) = γ t
    have hh := congrFun hP (e t)
    change (P (e t) : AddCircle L) = γ (e.symm (e t)) at hh
    rwa [e.symm_apply_apply] at hh
  · have hzero : e ⟨0,le_rfl,hT.le⟩ = 0 := by
      apply Subtype.ext
      change ((e ⟨0,le_rfl,hT.le⟩ : I) : ℝ) = 0
      simp only [e,iccHomeoI_apply_coe,sub_self,zero_div]
    change P (e ⟨0,le_rfl,hT.le⟩) ∈ _
    rw [hzero,h₀]
    simpa only [w,zero_add] using ((AddCircle.equivIco L 0) (Γ 0)).2

omit [Fact (0 < L)] in
/-- Two lifts with the same initial value agree for the entire path. -/
theorem circlePathLift_unique (F G : C(Icc (0 : ℝ) T, ℝ))
    (hproj : circlePathProjection (L := L) F = circlePathProjection G)
    (h₀ : F ⟨0,le_rfl,hT.le⟩ = G ⟨0,le_rfl,hT.le⟩) : F = G := by
  let : PreconnectedSpace (Icc (0 : ℝ) T) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  apply ContinuousMap.coe_injective
  exact (AddCircle.isCoveringMap_coe L).eq_of_comp_eq F.continuous G.continuous
    (congrArg (fun z : C(Icc (0 : ℝ) T, AddCircle L) => (z : Icc (0 : ℝ) T → AddCircle L)) hproj)
    ⟨0,le_rfl,hT.le⟩ h₀

/-- The canonical lift of a circle path, together with its Borel
measurability and its dependence only on the past at every time. -/
theorem exists_measurable_circlePathLift :
    ∃ D : C(Icc (0 : ℝ) T, AddCircle L) → C(Icc (0 : ℝ) T, ℝ), Measurable D ∧
      (∀ γ, circlePathProjection (D γ) = γ ∧ D γ ⟨0,le_rfl,hT.le⟩ ∈ Ico 0 L) ∧
      ∀ (t : Icc (0 : ℝ) T) (γ γ' : C(Icc (0 : ℝ) T, AddCircle L)),
        (∀ s ≤ t, γ s = γ' s) → D γ t = D γ' t := by
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT.le⟩
  let E := {F : C(Icc (0 : ℝ) T, ℝ) | F t₀ ∈ Ico 0 L}
  have hE : MeasurableSet E := (ContinuousMap.measurable_eval t₀) measurableSet_Ico
  let : StandardBorelSpace E := hE.standardBorel
  let proj : E → C(Icc (0 : ℝ) T, AddCircle L) := fun F => circlePathProjection F.val
  have hp : Measurable proj := circlePathProjection_measurable.comp measurable_subtype_coe
  have hinj : Function.Injective proj := by
    intro F G he
    apply Subtype.ext
    apply circlePathLift_unique (L := L) hT F.val G.val he
    have hF : F.val t₀ ∈ Ico 0 L := F.2
    have hG : G.val t₀ ∈ Ico 0 L := G.2
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      (by simpa only [zero_add] using hF) (by simpa only [zero_add] using hG)).mp
    exact congrArg (fun f : C(Icc (0 : ℝ) T,AddCircle L) => f t₀) he
  have hsurj : Function.Surjective proj := by
    intro γ
    obtain ⟨F,hF,hF₀⟩ := exists_circlePathLift hT γ
    exact ⟨⟨F,hF₀⟩,hF⟩
  let : Nonempty E := ⟨⟨ContinuousMap.const _ 0,⟨le_rfl,Fact.out (p := 0 < L)⟩⟩⟩
  let j := hp.measurableEmbedding hinj
  let D := fun γ => (j.invFun γ).val
  have hspec (γ) : circlePathProjection (D γ) = γ ∧ D γ t₀ ∈ Ico 0 L := by
    obtain ⟨F,rfl⟩ := hsurj γ
    change proj (j.invFun (proj F)) = proj F ∧ (j.invFun (proj F)).val t₀ ∈ _
    rw [j.leftInverse_invFun F]
    exact ⟨rfl,F.2⟩
  refine ⟨D,measurable_subtype_coe.comp j.measurable_invFun,hspec,?_⟩
  intro t γ γ' he
  let stop := (⟨fun s => min s t, continuous_id.min continuous_const⟩ : C(Icc (0 : ℝ) T,Icc (0 : ℝ) T))
  have hs : stop t₀ = t₀ := min_eq_left t.2.1
  have hproj : circlePathProjection (L := L) ((D γ).comp stop) =
      circlePathProjection ((D γ').comp stop) := by
    ext s : 1
    have h₁ := congrArg (fun f : C(Icc (0 : ℝ) T,AddCircle L) => f (stop s)) (hspec γ).1
    have h₂ := congrArg (fun f : C(Icc (0 : ℝ) T,AddCircle L) => f (stop s)) (hspec γ').1
    exact h₁.trans ((he (stop s) (min_le_right _ _)).trans h₂.symm)
  have h₀ : ((D γ).comp stop) t₀ = ((D γ').comp stop) t₀ := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (a := 0) (by simpa only [ContinuousMap.comp_apply,hs,zero_add] using (hspec γ).2)
      (by simpa only [ContinuousMap.comp_apply,hs,zero_add] using (hspec γ').2)).mp
    exact congrArg (fun f : C(Icc (0 : ℝ) T,AddCircle L) => f t₀) hproj
  have h := circlePathLift_unique (L := L) hT _ _ hproj h₀
  simpa only [ContinuousMap.comp_apply,show stop t = t from min_self t] using
    congrArg (fun f : C(Icc (0 : ℝ) T, ℝ) => f t) h

/-- The lifts of adapted circle paths are adapted to the same filtration. -/
theorem exists_adapted_circlePathLift
    {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(Icc (0 : ℝ) T, AddCircle L))
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t)) :
    ∃ Y : Ω → C(Icc (0 : ℝ) T, ℝ),
      (∀ t, Measurable[ℱ t] (fun w => Y w t)) ∧
        ∀ w, circlePathProjection (Y w) = X w ∧ Y w ⟨0,le_rfl,hT.le⟩ ∈ Ico 0 L := by
  obtain ⟨D,hD,hproj,hpast⟩ := exists_measurable_circlePathLift (L := L) hT
  refine ⟨D ∘ X,?_,fun w => hproj (X w)⟩
  intro t
  let stop := (⟨fun s => min s t,continuous_id.min continuous_const⟩ : C(Icc (0 : ℝ) T,Icc (0 : ℝ) T))
  have hm : Measurable[ℱ t] (fun w => (X w).comp stop) :=
    (@ContinuousMap.measurable_iff_eval (Icc (0 : ℝ) T) (AddCircle L)
      _ _ _ _ _ _ _ _ Ω (ℱ t) _).2
      (fun s => (hX (stop s)).mono (ℱ.mono (min_le_right s t)) le_rfl)
  have he (w : Ω) : D (X w) t = D ((X w).comp stop) t :=
    hpast t (X w) ((X w).comp stop) (fun s hs => by
      simp only [ContinuousMap.comp_apply, show stop s = s from min_eq_left hs])
  convert ((ContinuousMap.measurable_eval t).comp hD).comp hm using 1
  exact funext he

/-- Rectangular torus projection of a planar path. -/
def torusPathProjection (Lx Ly : ℝ) (P : VectorPath T) :
    C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly) :=
  (circlePathProjection (L := Lx) (ContinuousMap.fst.comp P)).prodMk
    (circlePathProjection (L := Ly) (ContinuousMap.snd.comp P))

theorem torusPathProjection_measurable (Lx Ly : ℝ) :
    Measurable (torusPathProjection (T := T) Lx Ly) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  have e : Measurable (fun P : VectorPath T => P t) := ContinuousMap.measurable_eval t
  exact ((AddCircle.continuous_mk' Lx).measurable.comp e.fst).prodMk
    ((AddCircle.continuous_mk' Ly).measurable.comp e.snd)

/-- A torus-valued continuous adapted state has a simultaneous adapted
lift in both coordinates, starting in the fundamental rectangle. -/
theorem exists_adapted_torusPathLift
    {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly))
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t)) :
    ∃ Y : Ω → VectorPath T, (∀ t, Measurable[ℱ t] (fun w => Y w t)) ∧
      ∀ w, torusPathProjection Lx Ly (Y w) = X w ∧
        (Y w ⟨0,le_rfl,hT.le⟩).1 ∈ Ico 0 Lx ∧ (Y w ⟨0,le_rfl,hT.le⟩).2 ∈ Ico 0 Ly := by
  obtain ⟨P,hP,hp⟩ := exists_adapted_circlePathLift (L := Lx) hT ℱ
    (fun w => ContinuousMap.fst.comp (X w)) (fun t => (hX t).fst)
  obtain ⟨Q,hQ,hq⟩ := exists_adapted_circlePathLift (L := Ly) hT ℱ
    (fun w => ContinuousMap.snd.comp (X w)) (fun t => (hX t).snd)
  refine ⟨fun w => (P w).prodMk (Q w),fun t => (hP t).prodMk (hQ t),fun w => ⟨?_,(hp w).2,(hq w).2⟩⟩
  ext t : 1
  exact Prod.ext (congrArg (fun z : C(Icc (0 : ℝ) T,AddCircle Lx) => z t) (hp w).1)
    (congrArg (fun z : C(Icc (0 : ℝ) T,AddCircle Ly) => z t) (hq w).1)

end LSV
