/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicLinearTimeConsistency
import LSV.ScalarPathBracketTime

/-! Local strong adjoint errors for the actual periodic Euler chain,
including consistency of the time-cell averaging and the mixed term. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace LSV.ClassicalPeriodicForwardData

variable {d : PlanarCoefficientField} {p pdot : ℝ × (ℝ × ℝ) → ℝ} {T Lx Ly : ℝ}

/-- The true normalized local defect, as the sum of the time freezing
error, drift-square correction and spatial Taylor remainder. -/
def cellError (d : PlanarCoefficientField) (p : ℝ × (ℝ × ℝ) → ℝ) (Lx Ly : ℝ) (t h : ℝ) : ℝ :=
  let μ := rectangleMeasure Lx Ly
  (∫ x, |(p (t+h,x)-p (t,x))/h-frozenCellAdjoint d p ((t,h),x)| ∂μ) +
  h*(∫ x, |frozenCellCorrection d p ((t,h),x)| ∂μ) +
  (∫ w : (ℝ × ℝ) × (ℝ × ℝ),
    |planarAdjointSourceRemainder (normalizedSource d p (t,h)) (Real.sqrt h) w.1 w.2|/h ∂μ.prod volume)

variable (D : ClassicalPeriodicForwardData d p pdot T Lx Ly)

include D

theorem cell_error_nonnegative (t h : ℝ) (hh : 0 ≤ h) :
    0 ≤ cellError d p Lx Ly t h :=
  add_nonneg (add_nonneg (integral_nonneg (fun _ => abs_nonneg _))
    (mul_nonneg hh (integral_nonneg (fun _ => abs_nonneg _))))
    (integral_nonneg (fun _ => div_nonneg (abs_nonneg _) hh))

theorem normalizedSource_integrated_expansion
    {t h : ℝ} (ha : (t,h) ∈ cellParameters T) (hh : 0 < h)
    (B : (ℝ × ℝ) → ℝ) (hB : Integrable B volume) (hB₂ : Integrable (fun z => (1+‖z‖)^2*B z) volume)
    (henv : ∀ n ≤ 2, ∀ x z, ‖iteratedFDeriv ℝ n (fun y => normalizedSource d p (t,h) y z) x‖ ≤ B z)
    (x : ℝ × ℝ) :
    let F := normalizedSource d p (t,h)
    let r := Real.sqrt h
    (∫ z, F (x-r • z) z) - (p (t,x)+ h*frozenCellAdjoint d p ((t,h),x)+
      h^2*frozenCellCorrection d p ((t,h),x)) = ∫ z, planarAdjointSourceRemainder F r x z := by
  obtain ⟨ε,hε,hfact⟩ := D.cholesky_factor
  let a := fun i z => averageCovariance d i ((t,h),z)
  let b := fun i z => averageDrift d i ((t,h),z)
  let L := fun i z => averageCholesky d i ((t,h),z)
  exact planar_normalized_adjoint_expansion_c2 (fun z => p (t,z)) b a L (D.density.spatial t ha.1)
    (fun i => (D.average_spatial.1 i).spatial (t,h) (mem_univ _))
    (fun i => (D.average_spatial.2 i).spatial (t,h) (mem_univ _))
    (fun i => (D.cholesky_continuousSpatialDerivatives i).spatial (t,h) (mem_univ _))
    (fun x => ⟨ne_of_gt ((Real.sqrt_pos.mpr hε).trans_le (hfact _ _).1),
      ne_of_gt ((Real.sqrt_pos.mpr hε).trans_le (hfact _ _).2.1),(hfact _ _).2.2⟩)
    h hh B hB hB₂ henv x

/-- The actual local defect controls the change of every bounded
continuous periodic test under a genuine Euler step. -/
theorem local_test_error (hx : 0 < Lx) (hy : 0 < Ly) {t h : ℝ}
    (ht : 0 ≤ t) (hh : 0 < h) (htT : t+h ≤ T)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (hφp : PeriodicXY φ Lx Ly)
    (Bφ : ℝ) (hφB : ∀ x, ‖φ x‖ ≤ Bφ) :
    |(∫ x, p (t,x)*(∫ y, φ y ∂(d.eulerStep t h).kernel x) ∂rectangleMeasure Lx Ly) -
      (∫ x, p (t+h,x)*φ x ∂rectangleMeasure Lx Ly)| ≤ Bφ*(h*cellError d p Lx Ly t h) := by
  let μ := rectangleMeasure Lx Ly
  let F := normalizedSource d p (t,h)
  let r := Real.sqrt h
  let A := fun x => frozenCellAdjoint d p ((t,h),x)
  let C := fun x => frozenCellCorrection d p ((t,h),x)
  let R (w : (ℝ × ℝ) × (ℝ × ℝ)) := planarAdjointSourceRemainder F r w.1 w.2
  let Δ := fun x => p (t,x)+h*A x+h^2*C x+(∫ z, R (x,z))-p (t+h,x)
  have htI : t ∈ Icc 0 T := ⟨ht,by linarith⟩
  have hhI : h ∈ Icc 0 T := ⟨hh.le,by linarith⟩
  have hsI : t+h ∈ Icc 0 T := ⟨add_nonneg ht hh.le,htT⟩
  have ha : (t,h) ∈ cellParameters T := ⟨htI,hhI⟩
  obtain ⟨B,hBi,hB₂,hBq,hB⟩ := D.normalizedSource_uniform_envelope hx hy
  have hJoint := D.normalizedSource_joint ha
  have hEnv (x z : ℝ × ℝ) : ‖F x z‖ ≤ B z := by
    simpa only [norm_iteratedFDeriv_zero] using hB _ ha 0 (by decide) x z
  have hR : Integrable R (μ.prod volume) :=
    planarAdjointSourceRemainder_integrable_of_C2 F hJoint μ r B hBq (fun x z => by
      simpa only [spatial_norm_iteratedFDeriv_two] using hB _ ha 2 (by decide) x z)
  have hAi : Integrable A μ := by
    change Integrable A (rectangleMeasure Lx Ly)
    rw [rectangleMeasure,Measure.prod_restrict]
    exact (D.frozenCellAdjoint_continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ha,mem_univ _⟩)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hCi : Integrable C μ := by
    change Integrable C (rectangleMeasure Lx Ly)
    rw [rectangleMeasure,Measure.prod_restrict]
    exact (D.frozenCellCorrection_continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ha,mem_univ _⟩)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hpi (s : ℝ) (hs : s ∈ Icc 0 T) : Integrable (fun x => p (s,x)) μ := by
    change Integrable (fun x => p (s,x)) (rectangleMeasure Lx Ly)
    rw [rectangleMeasure,Measure.prod_restrict]
    exact (D.density.spatial s hs).continuous.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hRI := hR.integral_prod_left
  have hΔ : Integrable Δ μ :=
    ((((hpi t htI).add (hAi.const_mul h)).add (hCi.const_mul (h^2))).add hRI).sub (hpi _ hsI)
  have hDef (x : ℝ × ℝ) : (∫ z, F (x-r • z) z)-p (t+h,x) = Δ x := by
    have H := D.normalizedSource_integrated_expansion ha hh B hBi hB₂ (hB _ ha) x
    change (∫ z, F (x-r • z) z)-(p (t,x)+h*A x+h^2*C x) = ∫ z, R (x,z) at H
    dsimp only [Δ]
    linarith
  obtain ⟨ε,hε,hL⟩ := D.cholesky_factor
  have hKernel (x : ℝ × ℝ) :
      p (t,x)*(∫ y, φ y ∂(d.eulerStep t h).kernel x) = ∫ z, F x z*φ (x+r • z) := by
    have hb (i : Fin 2) := averageDrift_eq d i t h hh
    have hc (i : Fin 3) := averageCovariance_eq d i t h hh
    have hLA (i : Fin 3) : (fun y => averageCholesky d i ((t,h),y)) =
        fun y => planarCholesky (d.eulerAveragedCovariance t h 0 y)
          (d.eulerAveragedCovariance t h 1 y) (d.eulerAveragedCovariance t h 2 y) i := by
      unfold averageCholesky
      simp only [← hc]
    have hFA : F = planarAdjointGaussianSource (fun y => p (t,y))
        (fun y => r*d.eulerAveragedDrift t h 0 y) (fun y => r*d.eulerAveragedDrift t h 1 y)
        (fun y => planarCholesky (d.eulerAveragedCovariance t h 0 y)
          (d.eulerAveragedCovariance t h 1 y) (d.eulerAveragedCovariance t h 2 y) 0)
        (fun y => planarCholesky (d.eulerAveragedCovariance t h 0 y)
          (d.eulerAveragedCovariance t h 1 y) (d.eulerAveragedCovariance t h 2 y) 1)
        (fun y => planarCholesky (d.eulerAveragedCovariance t h 0 y)
          (d.eulerAveragedCovariance t h 1 y) (d.eulerAveragedCovariance t h 2 y) 2) := by
      unfold F normalizedSource normalizedDrift
      simp only [← hLA,← hb]
      rfl
    rw [hFA]
    apply d.euler_normalized_source_test t h hh (fun y => p (t,y)) φ hφ.measurable
    intro y
    have h₀ := (Real.sqrt_pos.mpr hε).trans_le (hL (t,h) y).1
    have h₂ := (Real.sqrt_pos.mpr hε).trans_le (hL (t,h) y).2.1
    change 0 < (fun y => averageCholesky d 0 ((t,h),y)) y at h₀
    change 0 < (fun y => averageCholesky d 2 ((t,h),y)) y at h₂
    rw [hLA 0] at h₀
    rw [hLA 2] at h₂
    exact ⟨h₀.ne',h₂.ne'⟩
  have H := periodic_rectangle_weak_error hx.le hy.le F hJoint.continuous
    (fun z => D.normalizedSource_periodic (t,h) ha z) r (fun x => p (t+h,x)) (hpi _ hsI)
    B hBi hEnv Δ hΔ hDef φ hφ hφp Bφ hφB
  have hE (x : ℝ × ℝ) : |Δ x| ≤
      h*|(p (t+h,x)-p (t,x))/h-A x|+h^2*|C x|+|∫ z, R (x,z)| := by
    have hη : Δ x = -h*((p (t+h,x)-p (t,x))/h-A x)+h^2*C x+∫ z, R (x,z) := by
      dsimp only [Δ]
      field_simp
      ring
    rw [hη]
    refine (abs_add_le ..).trans ?_
    have hAdd := abs_add_le (-h*((p (t+h,x)-p (t,x))/h-A x)) (h^2*C x)
    refine add_le_add_left (hAdd.trans_eq ?_) _
    simp only [abs_mul,abs_neg,abs_of_pos hh,abs_pow]
  have hErr : Integrable (fun x => (p (t+h,x)-p (t,x))/h-A x) μ :=
    (((hpi _ hsI).sub (hpi _ htI)).div_const h).sub hAi
  have h_bound := integral_mono hΔ.abs (((hErr.abs.const_mul h).add
    (hCi.abs.const_mul (h^2))).add hRI.abs) hE
  have hInner := integral_mono hRI.abs hR.abs.integral_prod_left
    (fun x => by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => R (x,z)))
  have hFub := integral_prod (fun w => |R w|) hR.abs
  have h_bound' : (∫ x, |Δ x| ∂μ) ≤ h*cellError d p Lx Ly t h := by
    have ha := integral_add ((hErr.abs.const_mul h).add (hCi.abs.const_mul (h^2))) hRI.abs
    have hb := integral_add (hErr.abs.const_mul h) (hCi.abs.const_mul (h^2))
    simp only [Pi.add_apply] at ha hb h_bound
    rw [ha,hb,integral_const_mul,integral_const_mul] at h_bound
    rw [← hFub] at hInner
    change (∫ x, |Δ x| ∂μ) ≤ h*((∫ x, |(p (t+h,x)-p (t,x))/h-A x| ∂μ) +
      h*(∫ x, |C x| ∂μ) + ∫ w, |R w|/h ∂μ.prod volume)
    rw [integral_div]
    calc
      _ ≤ h*(∫ x, |(p (t+h,x)-p (t,x))/h-A x| ∂μ)+h^2*(∫ x, |C x| ∂μ) +
        ∫ w, |R w| ∂μ.prod volume := h_bound.trans (add_le_add_right hInner _)
      _ = _ := by field_simp
  simp_rw [hKernel]
  exact H.trans (mul_le_mul_of_nonneg_left h_bound' ((norm_nonneg _).trans (hφB 0)))

/-- All three normalized defects vanish along any sequence of cells
whose mesh goes to zero, uniformly in the choice of cell locations. -/
theorem cell_error_tendsto (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (t h : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) (hh : ∀ n, 0 < h n)
    (hend : ∀ n, t n+h n ≤ T) (hlim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => cellError d p Lx Ly (t n) (h n)) atTop (𝓝 0) := by
  let μ := rectangleMeasure Lx Ly
  let a (n : ℕ) := (t n,h n)
  have ha (n : ℕ) : a n ∈ cellParameters T :=
    ⟨⟨ht n,by linarith [hend n,(hh n).le]⟩,⟨(hh n).le,by linarith [hend n,ht n]⟩⟩
  let E (n : ℕ) := ∫ x, |(p (t n+h n,x)-p (t n,x))/h n-frozenCellAdjoint d p (a n,x)| ∂μ
  let C (n : ℕ) := h n*(∫ x, |frozenCellCorrection d p (a n,x)| ∂μ)
  let R (n : ℕ) := ∫ w : (ℝ × ℝ) × (ℝ × ℝ),
    |planarAdjointSourceRemainder (normalizedSource d p (a n)) (Real.sqrt (h n)) w.1 w.2|/h n ∂μ.prod volume
  have hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 Lx ×ˢ Icc 0 Ly := by
    change ∀ᵐ x ∂rectangleMeasure Lx Ly, _
    rw [rectangleMeasure,Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hE : Tendsto E atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' := ε/(1+μ.real univ)
    have hε' : 0 < ε' := div_pos hε (by positivity)
    obtain ⟨η,hη,hU⟩ := D.cell_temporal_error_uniform hT hε'
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim η hη
    refine ⟨N,fun n hn => ?_⟩
    have hhη : h n < η := by
      simpa only [Real.dist_eq,sub_zero,abs_of_pos (hh n)] using hN n hn
    have hbound : ‖E n‖ ≤ ε'*μ.real univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [hμ] with x hx
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hU (t n) (h n) (ht n) (hh n) (hend n) hhη x hx
    rw [dist_zero_right]
    refine hbound.trans_lt ?_
    dsimp [ε']
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hC : Tendsto C atTop (𝓝 0) := by
    let K := cellParameters T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
      (D.frozenCellCorrection_continuous.mono (fun _ hz => ⟨hz.1,mem_univ _⟩))
    apply squeeze_zero (fun n => mul_nonneg (hh n).le (integral_nonneg (fun _ => abs_nonneg _))) ?_
      (show Tendsto (fun n => h n*(|B| * μ.real univ)) atTop (𝓝 0) by simpa using hlim.mul_const (|B| * μ.real univ))
    intro n
    apply mul_le_mul_of_nonneg_left _ (hh n).le
    have hhC : ‖∫ x, |frozenCellCorrection d p (a n,x)| ∂μ‖ ≤ |B| * μ.real univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [hμ] with x hx
      rw [Real.norm_of_nonneg (abs_nonneg _),← Real.norm_eq_abs]
      exact (hB _ ⟨ha n,hx⟩).trans (le_abs_self B)
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hhC)
  have hR : Tendsto R atTop (𝓝 0) := by
    obtain ⟨B,hB,hB₂,hBq,hEnv⟩ := D.normalizedSource_uniform_envelope hx hy
    let r (n : ℕ) := Real.sqrt (h n)
    have hr : Tendsto r atTop (𝓝 0) := by
      change Tendsto (Real.sqrt ∘ h) atTop (𝓝 0)
      conv_rhs => rw [← Real.sqrt_zero]
      exact (show Tendsto Real.sqrt (𝓝 0) (𝓝 (Real.sqrt 0)) from Real.continuous_sqrt.continuousAt).comp
        (by simpa only [Real.sqrt_zero] using hlim)
    have H := tendsto_integrated_planar_adjoint_remainder_C2
      (isCompact_Icc.prod isCompact_Icc : IsCompact (cellParameters T)) (normalizedSource d p)
      (fun a ha z => (D.normalizedSource_spatial z).spatial a ha)
      (fun z R => (D.normalizedSource_spatial z).second.mono (fun _ hz => ⟨hz.1,mem_univ _⟩))
      μ B hBq (fun a ha x z => by simpa only [spatial_norm_iteratedFDeriv_two] using hEnv a ha 2 (by decide) x z)
      a ha r (fun n => Real.sqrt_pos.mpr (hh n)) hr
      (fun n => (continuous_planarAdjointSourceRemainder_of_C2 _ (D.normalizedSource_joint (ha n)) (r n)).measurable)
    simpa only [R,r,Real.sq_sqrt (hh _).le] using H
  simpa only [cellError,E,C,R,a,μ,add_zero] using (hE.add hC).add hR

/-- Select the largest actual local defect on each finite Euler grid.
Its normalized value tends to zero by the arbitrary-cell estimate. -/
theorem grid_error_vanishes (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly) :
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ n k : ℕ, k < n+1 →
        cellError d p Lx Ly ((k : ℝ)*planarEulerMesh T n) (planarEulerMesh T n) ≤ e n := by
  let h := planarEulerMesh T
  have hM (n : ℕ) := Finset.exists_max_image (Finset.range (n+1))
    (fun k : ℕ => cellError d p Lx Ly ((k : ℝ)*h n) (h n)) (⟨0, Finset.mem_range.mpr (by omega)⟩)
  choose k hk hmax using hM
  let t (n : ℕ) := (k n : ℝ)*h n
  let e (n : ℕ) := cellError d p Lx Ly (t n) (h n)
  have hh (n : ℕ) : 0 < h n := planarEulerMesh_pos T hT n
  have ht (n : ℕ) : 0 ≤ t n := mul_nonneg (Nat.cast_nonneg _) (hh n).le
  have hEnd (n : ℕ) : t n+h n ≤ T := by
    have H : k n + 1 ≤ n+1 := Nat.succ_le_of_lt (Finset.mem_range.mp (hk n))
    have hC : ((k n : ℝ)+1) ≤ (n+1 : ℕ) := by exact_mod_cast H
    have he := mul_le_mul_of_nonneg_right hC (hh n).le
    rw [planarEulerMesh_covers T n] at he
    simpa only [add_mul,one_mul,t] using he
  exact ⟨e,fun n => D.cell_error_nonnegative _ _ (hh n).le,
    D.cell_error_tendsto hT hx hy t h ht hh hEnd (planarEulerMesh_tendsto_zero T),
    fun n j hj => hmax n j (Finset.mem_range.mpr hj)⟩


end LSV.ClassicalPeriodicForwardData
