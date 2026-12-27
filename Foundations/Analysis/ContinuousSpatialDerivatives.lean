/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Continuity of spatial derivatives with a separate parameter. No
differentiation in that parameter is needed. -/

open Set ContinuousLinearMap
open scoped ContDiff
set_option maxHeartbeats 1500000

noncomputable section

namespace LSV

/-- Continuous spatial derivatives through order two on a parameter set. -/
structure ContinuousSpatialDerivatives
    {P E F : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : P × E → F) (K : Set P) : Prop where
  spatial : ∀ a ∈ K, ContDiff ℝ 2 (fun x => g (a,x))
  value : ContinuousOn g (K ×ˢ univ)
  first : ContinuousOn (fun p : P × E => fderiv ℝ (fun x => g (p.1,x)) p.2) (K ×ˢ univ)
  second : ContinuousOn (fun p : P × E => fderiv ℝ (fderiv ℝ (fun x => g (p.1,x))) p.2) (K ×ˢ univ)

namespace ContinuousSpatialDerivatives

variable {P E F G : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set P}

theorem reparametrize {Q : Type*} [TopologicalSpace Q] {L : Set Q}
    {f : P × E → F} (hf : ContinuousSpatialDerivatives f K)
    (u : Q → P) (hu : ContinuousOn u L) (hmap : MapsTo u L K) :
    ContinuousSpatialDerivatives (fun w : Q × E => f (u w.1,w.2)) L := by
  let V := fun w : Q × E => (u w.1,w.2)
  have hc : ContinuousOn V (L ×ˢ (univ : Set E)) :=
    (hu.comp continuous_fst.continuousOn (fun _ hw => hw.1)).prodMk continuous_snd.continuousOn
  have hm : MapsTo V (L ×ˢ (univ : Set E)) (K ×ˢ (univ : Set E)) := fun _ h => ⟨hmap h.1,h.2⟩
  exact ⟨fun a ha => hf.spatial (u a) (hmap ha),hf.value.comp hc hm,hf.first.comp hc hm,hf.second.comp hc hm⟩

theorem prodMk {f : P × E → F} {g : P × E → G}
    (hf : ContinuousSpatialDerivatives f K) (hg : ContinuousSpatialDerivatives g K) :
    ContinuousSpatialDerivatives (fun z => (f z,g z)) K := by
  let D := fun p : P × E => (fderiv ℝ (fun x => f (p.1,x)) p.2).prod (fderiv ℝ (fun x => g (p.1,x)) p.2)
  let A := fun p : P × E => (fderiv ℝ (fderiv ℝ (fun x => f (p.1,x))) p.2).prod
    (fderiv ℝ (fderiv ℝ (fun x => g (p.1,x))) p.2)
  let pair : ((E →L[ℝ] F) × (E →L[ℝ] G)) →L[ℝ] (E →L[ℝ] F × G) :=
    (ContinuousLinearMap.prodL ℝ).toContinuousLinearMap
  let pair₂ : ((E →L[ℝ] E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] G)) →L[ℝ]
      (E →L[ℝ] (E →L[ℝ] F) × (E →L[ℝ] G)) := (ContinuousLinearMap.prodL ℝ).toContinuousLinearMap
  have he (a : P) (ha : a ∈ K) :
      fderiv ℝ (fun x => (f (a,x),g (a,x))) = fun x => D (a,x) := by
    funext x
    exact (((hf.spatial a ha).differentiable (by norm_num) x).hasFDerivAt.prodMk
      (((hg.spatial a ha).differentiable (by norm_num) x).hasFDerivAt)).fderiv
  have hD : ContinuousOn D (K ×ˢ (univ : Set E)) :=
    pair.continuous.comp_continuousOn (hf.first.prodMk hg.first)
  have hA : ContinuousOn A (K ×ˢ (univ : Set E)) :=
    pair₂.continuous.comp_continuousOn
      (hf.second.prodMk hg.second)
  refine ⟨fun a ha => (hf.spatial a ha).prodMk (hg.spatial a ha),hf.value.prodMk hg.value,?_,?_⟩
  · exact hD.congr (fun z hz => congrFun (he z.1 hz.1) z.2)
  · refine (continuousOn_const.clm_comp hA : ContinuousOn (fun p => pair.comp (A p)) _).congr ?_
    intro z hz
    change fderiv ℝ (fderiv ℝ (fun x => (f (z.1,x),g (z.1,x)))) z.2 = pair.comp (A z)
    rw [he z.1 hz.1]
    have hfd := ((hf.spatial z.1 hz.1).fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).differentiable
      (by norm_num) z.2
    have hgd := ((hg.spatial z.1 hz.1).fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).differentiable
      (by norm_num) z.2
    exact ((pair.hasFDerivAt).comp z.2 (hfd.hasFDerivAt.prodMk hgd.hasFDerivAt)).fderiv

theorem comp {f : P × E → F} (hf : ContinuousSpatialDerivatives f K)
    (g : F → G) (U : Set F) (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U)
    (hmap : MapsTo f (K ×ˢ univ) U) :
    ContinuousSpatialDerivatives (g ∘ f) K := by
  let S := K ×ˢ (univ : Set E)
  let D := fun p : P × E => fderiv ℝ (fun x => f (p.1,x)) p.2
  let H := fun p : P × E => fderiv ℝ (fderiv ℝ (fun x => f (p.1,x))) p.2
  have hdiff (a : P) (ha : a ∈ K) (x : E) :
      ContDiffAt ℝ 2 g (f (a,x)) := hg.contDiffAt (hU.mem_nhds (hmap ⟨ha,mem_univ _⟩))
  have hg1 : ContDiffOn ℝ 1 (fderiv ℝ g) U :=
    (hg.fderivWithin hU.uniqueDiffOn (by norm_num)).congr (fun x hx =>
      (fderivWithin_eq_fderiv (hU.uniqueDiffOn x hx) ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))).symm)
  have hg2 : ContinuousOn (fderiv ℝ (fderiv ℝ g)) U :=
    ((hg1.fderivWithin hU.uniqueDiffOn (m := 0) (by norm_num)).continuousOn).congr (fun x hx =>
      (fderivWithin_eq_fderiv (hU.uniqueDiffOn x hx)
        ((hg1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))).symm)
  let J := fun p : P × E => fderiv ℝ g (f p)
  let L := fun p : P × E => (fderiv ℝ (fderiv ℝ g) (f p)).comp (D p)
  have hJ : ContinuousOn J S := hg1.continuousOn.comp hf.value hmap
  have hL : ContinuousOn L S := (hg2.comp hf.value hmap).clm_comp hf.first
  have hD (a : P) (ha : a ∈ K) :
      fderiv ℝ (fun x => g (f (a,x))) = fun x => (J (a,x)).comp (D (a,x)) := by
    funext x
    exact (((hdiff a ha x).differentiableAt (by norm_num)).hasFDerivAt.comp x
      (((hf.spatial a ha).differentiable (by norm_num) x).hasFDerivAt)).fderiv
  refine ⟨?_,hg.continuousOn.comp hf.value hmap,?_,?_⟩
  · intro a ha
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hdiff a ha x).comp x (hf.spatial a ha).contDiffAt
  · exact (hJ.clm_comp hf.first).congr (fun z hz => congrFun (hD z.1 hz.1) z.2)
  · let Q := fun p : P × E => ((compL ℝ E F G (J p)).comp (H p)) +
      (((compL ℝ E F G).flip (D p)).comp (L p))
    have hQ : ContinuousOn Q S := by
      have hA := (compL ℝ E F G).continuous.comp_continuousOn hJ
      have hB := ((compL ℝ E F G).flip).continuous.comp_continuousOn hf.first
      exact (hA.clm_comp hf.second).add (hB.clm_comp hL)
    apply hQ.congr
    intro z hz
    change fderiv ℝ (fderiv ℝ (fun x => g (f (z.1,x)))) z.2 = Q z
    rw [hD z.1 hz.1]
    have hfd := ((hf.spatial z.1 hz.1).differentiable (by norm_num) z.2).hasFDerivAt
    have hj := (((hg1.contDiffAt (hU.mem_nhds (hmap hz))).differentiableAt (by norm_num)).hasFDerivAt.comp z.2 hfd)
    have hd := (((hf.spatial z.1 hz.1).fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).differentiable
      (by norm_num) z.2).hasFDerivAt
    exact (hj.clm_comp hd).fderiv

theorem of_parameter (g : P → F) (hg : ContinuousOn g K) :
    ContinuousSpatialDerivatives (fun w : P × E => g w.1) K := by
  refine ⟨fun t _ => (contDiff_const (c := g t) : ContDiff ℝ 2 (fun _ : E => g t)),hg.comp continuous_fst.continuousOn (fun _ hw => hw.1),?_,?_⟩
  · have H : ContinuousOn (fun _ : P × E => (0 : E →L[ℝ] F)) (K ×ˢ univ) := continuousOn_const
    refine H.congr (fun z _ => ?_)
    change fderiv ℝ (fun _ : E => g z.1) z.2 = 0
    exact fderiv_const_apply _
  · have H : ContinuousOn (fun _ : P × E => (0 : E →L[ℝ] E →L[ℝ] F)) (K ×ˢ univ) :=
      continuousOn_const
    refine H.congr (fun z _ => ?_)
    change fderiv ℝ (fderiv ℝ (fun _ : E => g z.1)) z.2 = 0
    have h : fderiv ℝ (fun _ : E => g z.1) = fun _ => 0 := funext (fun x => fderiv_const_apply (x := x) (g z.1))
    rw [h]
    exact fderiv_const_apply _


theorem comp_smooth {f : P × E → F} (hf : ContinuousSpatialDerivatives f K)
    (g : F → G) (hg : ContDiff ℝ 2 g) :
    ContinuousSpatialDerivatives (g ∘ f) K :=
  hf.comp g univ isOpen_univ hg.contDiffOn (fun _ _ => mem_univ _)

theorem mul {f g : P × E → ℝ} (hf : ContinuousSpatialDerivatives f K)
    (hg : ContinuousSpatialDerivatives g K) :
    ContinuousSpatialDerivatives (fun w => f w*g w) K :=
  (hf.prodMk hg).comp_smooth (fun z : ℝ × ℝ => z.1*z.2) (contDiff_fst.mul contDiff_snd)

theorem const_mul {f : P × E → ℝ} (hf : ContinuousSpatialDerivatives f K) (c : ℝ) :
    ContinuousSpatialDerivatives (fun w => c*f w) K :=
  hf.comp_smooth (fun x => c*x) (contDiff_const.mul contDiff_id)


theorem congr {f g : P × E → F} (h : ContinuousSpatialDerivatives f K)
    (he : EqOn g f (K ×ˢ univ)) :
    ContinuousSpatialDerivatives g K := by
  have H (t : P) (ht : t ∈ K) : (fun x => g (t,x)) = fun x => f (t,x) :=
    funext (fun x => he ⟨ht,mem_univ x⟩)
  refine ⟨fun t ht => by rw [H t ht]; exact h.spatial t ht,h.value.congr he,?_,?_⟩
  · exact h.first.congr (fun z hz => by change fderiv ℝ (fun x => g (z.1,x)) z.2 = _; rw [H z.1 hz.1])
  · exact h.second.congr (fun z hz => by change fderiv ℝ (fderiv ℝ (fun x => g (z.1,x))) z.2 = _; rw [H z.1 hz.1])


theorem add {f g : P × E → ℝ} (hf : ContinuousSpatialDerivatives f K)
    (hg : ContinuousSpatialDerivatives g K) :
    ContinuousSpatialDerivatives (fun w => f w+g w) K :=
  (hf.prodMk hg).comp_smooth (fun z : ℝ × ℝ => z.1+z.2) (contDiff_fst.add contDiff_snd)

theorem sub {f g : P × E → ℝ} (hf : ContinuousSpatialDerivatives f K)
    (hg : ContinuousSpatialDerivatives g K) :
    ContinuousSpatialDerivatives (fun w => f w-g w) K :=
  (hf.prodMk hg).comp_smooth (fun z : ℝ × ℝ => z.1-z.2) (contDiff_fst.sub contDiff_snd)

theorem inv {f : P × E → ℝ} (hf : ContinuousSpatialDerivatives f K)
    (h₀ : ∀ w ∈ K ×ˢ univ, f w ≠ 0) : ContinuousSpatialDerivatives (fun w => (f w)⁻¹) K :=
  hf.comp (fun z : ℝ => z⁻¹) {0}ᶜ isClosed_singleton.isOpen_compl
    (contDiffOn_id.inv (fun _ hx => hx)) (fun w hw => h₀ w hw)

theorem exp {f : P × E → ℝ} (hf : ContinuousSpatialDerivatives f K) :
    ContinuousSpatialDerivatives (fun w => Real.exp (f w)) K :=
  hf.comp_smooth Real.exp Real.contDiff_exp


end ContinuousSpatialDerivatives
end LSV
