/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicTwoDriverEquation
import LSV.PlanarEulerGridTimes
import LSV.PlanarContinuousPathLimit
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Marginal convergence of a periodic Euler chain from a local bound
on errors against bounded periodic tests. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

noncomputable section

namespace LSV

/-- Weak convergence of continuous-path laws also permits evaluation at
a convergent sequence of deterministic time points. -/
theorem tendsto_planar_path_evaluation
    {T : ℝ} (P : ProbabilityMeasure (VectorPath T))
    (Pₙ : ℕ → ProbabilityMeasure (VectorPath T)) (hP : Tendsto Pₙ atTop (𝓝 P))
    (t : Icc (0 : ℝ) T) (tₙ : ℕ → Icc (0 : ℝ) T) (ht : Tendsto tₙ atTop (𝓝 t)) :
    Tendsto (fun n => (Pₙ n).map (fun f => f (tₙ n))) atTop (𝓝 (P.map (fun f => f t))) := by
  let e : VectorPath T × Icc (0 : ℝ) T → ℝ × ℝ := fun w => w.1 w.2
  have he : Continuous e := continuous_eval
  have hp := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hP.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp ht))
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp he
  have hmap (Q : ProbabilityMeasure (VectorPath T)) (s : Icc (0 : ℝ) T) :
      (Q.prod (diracProba s)).map e = Q.map (fun f => f s) := by
    apply Subtype.ext
    change ((Q.prod (diracProba s)).map e).toMeasure = (Q.map (fun f => f s)).toMeasure
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
    change (((Q : Measure (VectorPath T)).prod (Measure.dirac s)).map e) = (Q : Measure (VectorPath T)).map _
    rw [Measure.prod_dirac]
    exact Measure.map_map he.measurable
      (show Measurable (fun f : VectorPath T => (f,s)) from measurable_id.prodMk measurable_const)
  simpa only [hmap,Function.comp_apply] using hl

namespace PlanarGaussianStep

/-- Translation-equivariant Gaussian updates preserve the periodic
bounded continuous tests, with the same bound. -/
theorem periodic_test_kernel
    (d : PlanarGaussianStep) (Lx Ly : ℝ)
    (hc : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => d.update w.1 w.2))
    (hx : ∀ x g, d.update (x+(Lx,0)) g = d.update x g+(Lx,0))
    (hy : ∀ x g, d.update (x+(0,Ly)) g = d.update x g+(0,Ly))
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (hper : PeriodicXY φ Lx Ly)
    (B : ℝ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    let ψ := fun x => ∫ y, φ y ∂d.kernel x
    Continuous ψ ∧ PeriodicXY ψ Lx Ly ∧ ∀ x, ‖ψ x‖ ≤ B := by
  intro ψ
  let F := fun x z => φ (d.update x z)
  have he : ψ = fun x => ∫ z, F x z ∂planarStandardGaussian :=
    funext (fun x => d.integral_kernel x φ hφ.measurable)
  have hFm (x : ℝ × ℝ) : AEStronglyMeasurable (F x) planarStandardGaussian :=
    (hφ.comp (hc.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hbound (x : ℝ × ℝ) : ∀ᵐ z ∂planarStandardGaussian, ‖F x z‖ ≤ B :=
    ae_of_all _ (fun z => hB (d.update x z))
  rw [he]
  refine ⟨continuous_of_dominated hFm hbound (integrable_const B)
    (ae_of_all _ (fun z => hφ.comp (hc.comp (continuous_id.prodMk continuous_const)))),?_,?_⟩
  · have H (z : ℝ × ℝ) : PeriodicXY (fun x => F x z) Lx Ly := by
      refine ⟨fun y x => ?_,fun x y => ?_⟩
      · have hh := hx (x,y) z
        simp only [Prod.mk_add_mk,add_zero] at hh
        change φ (d.update (x+Lx,y) z) = φ (d.update (x,y) z)
        rw [hh]
        rcases d.update (x,y) z with ⟨u,v⟩
        simpa only [Prod.mk_add_mk,add_zero] using hper.1 v u
      · have hh := hy (x,y) z
        simp only [Prod.mk_add_mk,add_zero] at hh
        change φ (d.update (x,y+Ly) z) = φ (d.update (x,y) z)
        rw [hh]
        rcases d.update (x,y) z with ⟨u,v⟩
        simpa only [Prod.mk_add_mk,add_zero] using hper.2 u v
    exact ⟨fun y x => integral_congr_ae (ae_of_all _ (fun z => (H z).1 y x)),
      fun x y => integral_congr_ae (ae_of_all _ (fun z => (H z).2 x y))⟩
  · intro x
    exact (norm_integral_le_of_norm_le_const (hbound x)).trans_eq (by simp)

end PlanarGaussianStep

/-- A local defect for the propagated periodic tests accumulates as the
sum of the one-step error bounds. -/
theorem periodicGaussianMarginal_error
    (d : ℕ → PlanarGaussianStep) (Q : ℕ → ProbabilityMeasure (ℝ × ℝ)) (Lx Ly : ℝ)
    (B : ℝ) (R : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ n < N, ∀ φ : ℝ × ℝ → ℝ, Continuous φ → PeriodicXY φ Lx Ly →
      (∀ x, ‖φ x‖ ≤ B) →
      let ψ := fun x => ∫ y, φ y ∂(d n).kernel x
      Continuous ψ ∧ PeriodicXY ψ Lx Ly ∧ (∀ x, ‖ψ x‖ ≤ B) ∧
        |(∫ x, ψ x ∂(Q n : Measure _))-(∫ x, φ x ∂(Q (n+1) : Measure _))| ≤ R n) :
    ∀ n ≤ N, ∀ φ : ℝ × ℝ → ℝ, Continuous φ → PeriodicXY φ Lx Ly →
      (∀ x, ‖φ x‖ ≤ B) →
      |(∫ x, φ x ∂(planarGaussianMarginal d (Q 0) n : Measure _)) -
       (∫ x, φ x ∂(Q n : Measure _))| ≤ ∑ j ∈ Finset.range n, R j := by
  intro n
  induction n with
  | zero =>
    simp [planarGaussianMarginal_zero]
  | succ n ih =>
    intro hn φ hc hp hb
    let ψ := fun x => ∫ y, φ y ∂(d n).kernel x
    obtain ⟨hψ,hψp,hψb,hR⟩ := hstep n (by omega) φ hc hp hb
    let μ := (planarGaussianMarginal d (Q 0) n : Measure (ℝ × ℝ))
    have hi : Integrable φ ((d n).kernel ∘ₘ μ) :=
      (integrable_const B).mono' hc.aestronglyMeasurable (ae_of_all _ hb)
    have he : (∫ x, φ x ∂(planarGaussianMarginal d (Q 0) (n+1) : Measure _)) =
        ∫ x, ψ x ∂μ := by
      rw [planarGaussianMarginal_succ]
      change (∫ x, φ x ∂(d n).kernel ∘ₘ μ) = _
      rw [Measure.comp_eq_comp_const_apply,Kernel.integral_comp]
      · simp [ψ]
      · rwa [← Measure.comp_eq_comp_const_apply]
    rw [he,Finset.sum_range_succ]
    exact (abs_sub_le _ (∫ x, ψ x ∂(Q n : Measure _)) _).trans
      (add_le_add (ih (by omega) ψ hψ hψp hψb) hR)

/-- Identification of the periodic one-time marginals of the same
continuous-path Euler limit, from vanishing periodic one-step defects. -/
theorem PlanarCoefficientField.periodic_marginals_of_euler_defect
    (d : PlanarCoefficientField) (T : ℝ) (hT : 0 < T) (Lx Ly : ℝ)
    [Fact (0 < Lx)] [Fact (0 < Ly)]
    (Q : ℝ → ProbabilityMeasure (ℝ × ℝ)) (hQ : ContinuousOn Q (Icc 0 T))
    (e : ℕ → ℝ) (he₀ : ∀ n, 0 ≤ e n) (he : Tendsto e atTop (𝓝 0))
    (hstep : ∀ n k : ℕ, k < n+1 →
      let h := planarEulerMesh T n
      let S := d.eulerStep ((k : ℝ)*h) h
      ∀ φ : ℝ × ℝ → ℝ, Continuous φ → PeriodicXY φ Lx Ly →
        ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) →
        let ψ := fun x => ∫ y, φ y ∂S.kernel x
        Continuous ψ ∧ PeriodicXY ψ Lx Ly ∧ (∀ x, ‖ψ x‖ ≤ B) ∧
          |(∫ x, ψ x ∂(Q ((k : ℝ)*h) : Measure _)) -
            (∫ x, φ x ∂(Q (((k+1 : ℕ) : ℝ)*h) : Measure _))| ≤ B*(h*e n))
    (P : ProbabilityMeasure (VectorPath T)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hlim : Tendsto (fun n => d.eulerContinuousLaw T (σ n+1) (planarEulerMesh T (σ n)) (Q 0))
      atTop (𝓝 P)) :
    ∀ t : Icc (0 : ℝ) T,
      P.map (fun x => rectangularTorusPoint Lx Ly (x t)) =
        (Q t.val).map (rectangularTorusPoint Lx Ly) := by
  intro t
  let c := rectangularTorusPoint Lx Ly
  have hc : Continuous c := rectangularTorusPoint_continuous Lx Ly
  let s n := planarEulerRightTime T hT (σ n) t
  let j n := planarEulerRightIndex T (σ n) t
  let h n := planarEulerMesh T (σ n)
  let Y n := d.eulerContinuousLaw T (σ n+1) (h n) (Q 0)
  have ht := (planarEulerRightTime_tendsto T hT t).comp hσ.tendsto_atTop
  have hlim₁ := tendsto_planar_path_evaluation P Y hlim t s ht
  have hQc : Continuous (fun t : Icc (0 : ℝ) T => Q t.val) :=
    hQ.comp_continuous continuous_subtype_val (fun u => u.2)
  have hlim₂ : Tendsto (fun n => Q (s n).val) atTop (𝓝 (Q t.val)) :=
    (show Tendsto (fun u : Icc (0 : ℝ) T => Q u.val) (𝓝 t) (𝓝 (Q t.val)) from hQc.continuousAt).comp ht
  let A n := ((Y n).map (fun f => f (s n))).map c
  have hA := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim₁ hc
  suffices H : Tendsto A atTop (𝓝 ((Q t.val).map c)) by
    have H' := tendsto_nhds_unique hA H
    have hm : (P.map (fun f => f t)).map c = P.map (fun f => c (f t)) := by
      apply Subtype.ext
      change ((P.map (fun f => f t)).map c).toMeasure = (P.map (fun f => c (f t))).toMeasure
      rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
      exact Measure.map_map hc.measurable (ContinuousMap.measurable_eval t)
    exact hm.symm.trans H'
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  let ψ := φ.compContinuous ⟨c,hc⟩
  have hψp : PeriodicXY ψ Lx Ly := by
    refine ⟨fun y x => ?_,fun x y => ?_⟩
    · change φ (((x+Lx : ℝ) : AddCircle Lx),(y : AddCircle Ly)) =
        φ ((x : AddCircle Lx),(y : AddCircle Ly))
      simp
    · change φ ((x : AddCircle Lx),((y+Ly : ℝ) : AddCircle Ly)) =
        φ ((x : AddCircle Lx),(y : AddCircle Ly))
      simp
  have hsum (n : ℕ) :
      |(∫ x, φ x ∂(A n : Measure _))-(∫ x, ψ x ∂(Q (s n).val : Measure _))| ≤
        ‖ψ‖*(T*e (σ n)) := by
    let S (k : ℕ) := d.eulerStep ((k : ℝ)*h n) (h n)
    let Qn (k : ℕ) := Q ((k : ℝ)*h n)
    have hQn₀ : Qn 0 = Q 0 := by simp [Qn]
    have hn := (planarEulerRightIndex_bounds T hT (σ n) t).1
    have hlocal := periodicGaussianMarginal_error S Qn Lx Ly ‖ψ‖
      (fun _ => ‖ψ‖*(h n*e (σ n))) (σ n+1)
      (fun k hk g hg hgp hgB => hstep (σ n) k hk g hg hgp ‖ψ‖ hgB) (j n) hn
      ψ ψ.continuous hψp ψ.norm_coe_le_norm
    have heval : (Y n).map (fun f => f (s n)) = planarGaussianMarginal S (Q 0) (j n) :=
      planarGaussianContinuousLaw_grid S (Q 0) T (σ n+1) (j n) hn (h n)
        (planarEulerMesh_pos T hT (σ n)).ne' (s n).2
    have heq : (∫ x, φ x ∂(A n : Measure _)) =
        ∫ x, ψ x ∂(planarGaussianMarginal S (Q 0) (j n) : Measure _) := by
      change (∫ x, φ x ∂((((Y n).map (fun f => f (s n))).map c) : Measure _)) = _
      rw [heval,ProbabilityMeasure.toMeasure_map]
      exact integral_map hc.measurable.aemeasurable φ.continuous.aestronglyMeasurable
    rw [heq]
    rw [hQn₀, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlocal
    refine hlocal.trans ?_
    have hj : (j n : ℝ)*h n ≤ T := (s n).2.2
    have H := mul_le_mul_of_nonneg_right hj (mul_nonneg (norm_nonneg ψ) (he₀ (σ n)))
    calc
      _ = ((j n : ℝ)*h n)*(‖ψ‖*e (σ n)) := by ring
      _ ≤ _ := H
      _ = _ := by ring
  have H := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim₂) ψ
  have hdiff : Tendsto (fun n => (∫ x, φ x ∂(A n : Measure _)) -
      (∫ x, ψ x ∂(Q (s n).val : Measure _))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by simpa only [Real.norm_eq_abs] using hsum n)
    simpa only [mul_zero,Function.comp_apply] using ((he.comp hσ.tendsto_atTop).const_mul T).const_mul ‖ψ‖
  have hi : (∫ x, φ x ∂((Q t.val).map c : Measure _)) = ∫ x, ψ x ∂(Q t.val : Measure _) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map hc.measurable.aemeasurable φ.continuous.aestronglyMeasurable
  rw [hi]
  simpa only [sub_add_cancel,zero_add] using hdiff.add H


end LSV
