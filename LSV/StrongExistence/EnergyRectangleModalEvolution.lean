/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyRectanglePolynomials
import LSV.StrongExistence.EnergyEntropyFunctional

/-! Finite real Fourier curves inherit the genuine time primitive
and its derivative from the weak periodic divergence equation. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ContDiff Topology

noncomputable section

namespace LSV.CommonMarginal

private theorem complex_primitive_absolutelyContinuous {a b : ℝ} (z₀ : ℂ) (d : ℝ → ℂ)
    (hd : IntervalIntegrable d volume a b) :
    AbsolutelyContinuousOnInterval (fun t => z₀+∫ s in a..t, d s) a b := by
  let U := fun t => z₀+∫ s in a..t, d s
  have coord (A : ℂ →L[ℝ] ℝ) : AbsolutelyContinuousOnInterval (fun t => A (U t)) a b := by
    have hI : IntervalIntegrable (fun t => A (d t)) volume a b :=
      ⟨A.integrable_comp hd.1,A.integrable_comp hd.2⟩
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => A z₀) a b :=
      (contDiff_const : ContDiff ℝ 1 _).contDiffOn.absolutelyContinuousOnInterval
    apply (hc.add (hI.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)).congr
    intro t ht
    change A z₀+(∫ s in a..t, A (d s))=A (z₀+∫ s in a..t, d s)
    rw [map_add,A.intervalIntegral_comp_comm (hd.mono_set (uIcc_subset_uIcc_left ht))]
  have hr := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (coord Complex.reCLM)
  let A : ℝ →L[ℝ] ℂ := Complex.ofRealCLM.smulRight Complex.I
  have hi := A.lipschitzWith.comp_absolutelyContinuousOnInterval (coord Complex.imCLM)
  refine (hr.add hi).congr ?_
  intro t _
  exact Complex.re_add_im (U t)

private theorem absolutelyContinuous_finset_sum {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0:E))).contDiffOn.absolutelyContinuousOnInterval
  | insert i s hi ih =>
      have h := (hf i (Finset.mem_insert_self i s)).add
        (ih fun n hn => hf n (Finset.mem_insert_of_mem hn))
      exact h.congr (fun t _ => by
        change f i t+(∑ n ∈ s, f n t)=_
        rw [Finset.sum_insert hi])

/-- Each mode of the continuous representative is absolutely
continuous with the original trace and differentiated current. -/
theorem rectangle_divergence_mode_evolution {T Lx Ly : ℝ} (hT : 0 < T)
    (hx : 0 < Lx) (hy : 0 < Ly) (u U J K : ℝ → RectangleState Lx Ly)
    (u₀ : RectangleState Lx Ly) (hU : ContinuousOn U (Icc 0 T)) (he : U=ᵐ[activeTimeMeasure T] u)
    (hJ : MemLp J 2 (activeTimeMeasure T)) (hK : MemLp K 2 (activeTimeMeasure T))
    (heq : HasTraceDivergence T u J K u₀) (n : Fin 2 → ℤ) :
    let b := rectangleFourierBasis hx hy
    let l := (2*Real.pi)*(n 0:ℝ)/Lx
    let m := (2*Real.pi)*(n 1:ℝ)/Ly
    let d := fun t => ((l:ℂ)*Complex.I*⟪b n,J t⟫_ℂ + (m:ℂ)*Complex.I*⟪b n,K t⟫_ℂ)/2
    let c := fun t => ⟪b n,U t⟫_ℂ
    AbsolutelyContinuousOnInterval c 0 T ∧
      ∀ᵐ t ∂activeTimeMeasure T, HasDerivAt c (d t) t := by
  intro b l m d c
  obtain ⟨hd,hp⟩ := rectangle_divergence_mode_primitive hT hx hy u J K u₀ hJ hK heq n
  let P := fun t => ⟪b n,u₀⟫_ℂ+∫ s in 0..t, d s
  have hP : AbsolutelyContinuousOnInterval P 0 T :=
    complex_primitive_absolutelyContinuous _ _ hd
  have cP (f : ℝ → ℂ) (hf : ContinuousOn f (uIcc 0 T)) : ContinuousOn f (Icc 0 T) :=
    hf.mono (by rw [uIcc_of_le hT.le])
  have ec : EqOn c P (Icc 0 T) := by
    refine Measure.eqOn_Icc_of_ae_eq volume hT.ne ?_
      ((innerSL ℂ (b n)).continuous.comp_continuousOn hU) (cP P hP.continuousOn)
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (he.and hp).mono (fun t h => (congrArg (fun w => ⟪b n,w⟫_ℂ) h.1).trans h.2)
  refine ⟨hP.congr (fun t ht => (ec (by simpa only [uIcc_of_le hT.le] using ht)).symm),?_⟩
  have hh : ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt c (d t) t := by
    filter_upwards [ae_restrict_of_ae (s := Ioo 0 T) hd.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with t ht ht'
    have hmem : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht'
    have hp := (ht hmem 0 left_mem_uIcc).const_add ⟪b n,u₀⟫_ℂ
    apply hp.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with s h
    exact ec h
  unfold activeTimeMeasure
  rwa [← restrict_Ioo_eq_restrict_Ioc]

/-- Every finite projection is an absolutely continuous real L²
curve, with derivative given by the same finite set of current modes. -/
theorem rectangle_real_projection_evolution {T Lx Ly : ℝ} (hT : 0 < T)
    (hx : 0 < Lx) (hy : 0 < Ly) (u U J K : ℝ → RectangleState Lx Ly)
    (u₀ : RectangleState Lx Ly) (hU : ContinuousOn U (Icc 0 T)) (he : U=ᵐ[activeTimeMeasure T] u)
    (hJ : MemLp J 2 (activeTimeMeasure T)) (hK : MemLp K 2 (activeTimeMeasure T))
    (heq : HasTraceDivergence T u J K u₀) (s : Finset (Fin 2 → ℤ)) :
    let ν := (cellMeasure Lx).prod (cellMeasure Ly)
    let b := rectangleFourierBasis hx hy
    let A := Complex.reCLM.compLpL 2 ν
    let l := fun n : Fin 2 → ℤ => (2*Real.pi)*(n 0:ℝ)/Lx
    let m := fun n : Fin 2 → ℤ => (2*Real.pi)*(n 1:ℝ)/Ly
    let d := fun n t => ((l n:ℂ)*Complex.I*⟪b n,J t⟫_ℂ + (m n:ℂ)*Complex.I*⟪b n,K t⟫_ℂ)/2
    let P := fun t => A (hilbertPartialSum b s (U t))
    let V := fun t => A (∑ n ∈ s, d n t • b n)
    AbsolutelyContinuousOnInterval P 0 T ∧
      ∀ᵐ t ∂activeTimeMeasure T, HasDerivAt P (V t) t := by
  intro ν b A l m d P V
  have hm (n : Fin 2 → ℤ) := rectangle_divergence_mode_evolution hT hx hy u U J K u₀ hU he hJ hK heq n
  let f (n : Fin 2 → ℤ) : ℂ →L[ℝ] RectangleState Lx Ly :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (b n)).restrictScalars ℝ
  have hf (n : Fin 2 → ℤ) (w : ℂ) : f n w=w • b n := by simp [f]
  have hh (n : Fin 2 → ℤ) :
      AbsolutelyContinuousOnInterval (fun t => f n ⟪b n,U t⟫_ℂ) 0 T :=
    (f n).lipschitzWith.comp_absolutelyContinuousOnInterval (hm n).1
  have hP : P = fun t => A (∑ n ∈ s, f n ⟪b n,U t⟫_ℂ) := by
    funext t
    simp only [P,hilbertPartialSum_apply,hf]
  rw [hP]
  constructor
  · exact A.lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuous_finset_sum s (fun n t => f n ⟪b n,U t⟫_ℂ) (fun n _ => hh n))
  · filter_upwards [ae_all_iff.2 (fun n => (hm n).2)] with t ht
    have h₁ := HasDerivAt.fun_sum (u := s) (fun n _ =>
      (f n).hasFDerivAt.comp_hasDerivAt t (ht n))
    have h₂ := A.hasFDerivAt.comp_hasDerivAt t h₁
    simpa only [hf,V,d,l,m,b,Function.comp_def] using h₂

end LSV.CommonMarginal
