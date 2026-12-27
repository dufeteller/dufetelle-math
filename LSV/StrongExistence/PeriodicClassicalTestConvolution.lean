/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.FourierKernelTestApproximation
import LSV.StrongExistence.ClassicalCylinderRegularity

/-! Spatial convolution respects the actual C² test derivatives in the
weak equation, with no smoothness assumption beyond the classical jets. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV

/-- Transferring a directional derivative to the periodic test requires
only one continuous derivative. -/
theorem periodicSpatialConvolution_fderiv_apply_c1 (Lx Ly : ℝ)
    (hx : 0 ≤ Lx) (hy : 0 ≤ Ly) (K F : ℝ × ℝ → ℝ)
    (hK : Continuous K) (pK : PeriodicXY K Lx Ly)
    (hF : ContDiff ℝ 1 F) (pF : PeriodicXY F Lx Ly)
    (z v : ℝ × ℝ) (pv : PeriodicXY (fun w => fderiv ℝ F w v) Lx Ly) :
    fderiv ℝ (periodicSpatialConvolution Lx Ly K F) z v =
      periodicSpatialConvolution Lx Ly K (fun w => fderiv ℝ F w v) z := by
  let G : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] ℝ) :=
    fun w => K w.2 • fderiv ℝ F (w.1-w.2)
  let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w => K w.2*F (w.1-w.2)
  have hc := (hF.continuous_fderiv (by norm_num))
  have cG : Continuous G := (hK.comp continuous_snd).smul
    (hc.comp (continuous_fst.sub continuous_snd))
  have cH : Continuous H := (hK.comp continuous_snd).mul
    (hF.continuous.comp (continuous_fst.sub continuous_snd))
  have hd (w u : ℝ × ℝ) : HasFDerivAt (fun y => H (y,u)) (G (w,u)) w := by
    have hh := (((hF.differentiable (by norm_num) (w-u)).hasFDerivAt).comp w
      ((hasFDerivAt_id w).sub_const u)).const_smul (K u)
    convert hh using 1 <;> simp [H,G,Function.comp_def]
    funext y
    rfl
  have he : periodicSpatialConvolution Lx Ly K F =
      fun w => ∫ u, H (w,u) ∂rectangleMeasure Lx Ly := by
    funext w
    rw [periodicSpatialConvolution_commuted Lx Ly hx hy K F pK pF w]
    exact rectIntegral_eq_product_integral Lx Ly (fun u => H (w,u))
      (hK.mul (hF.continuous.comp (continuous_const.sub continuous_id)))
  have ci : Continuous (fun u => G (z,u)) := cG.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun u => G (z,u)) (rectangleMeasure Lx Ly) := by
    rw [rectangleMeasure,Measure.prod_restrict]
    exact ci.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have cv : Continuous (fun w => fderiv ℝ F w v) := hc.clm_apply continuous_const
  rw [he,(hasFDerivAt_rectangle_parameter Lx Ly H G cH cG hd z).fderiv,
    ContinuousLinearMap.integral_apply hi,
    periodicSpatialConvolution_commuted Lx Ly hx hy K _ pK pv z,
    rectIntegral_eq_product_integral _ _ (fun u => K u*fderiv ℝ F (z-u) v)
      (hK.mul (cv.comp (continuous_const.sub continuous_id)))]
  apply integral_congr_ae
  exact ae_of_all _ (fun u => by simp [G])

/-- Convolution commutes with the six exact C² coordinates used by the
periodic generator. -/
theorem spatialTestJet_periodic_convolution_c2 (Lx Ly : ℝ)
    (hx : 0 ≤ Lx) (hy : 0 ≤ Ly) (K F : ℝ × ℝ → ℝ)
    (hK : Continuous K) (pK : PeriodicXY K Lx Ly)
    (hF : ContDiff ℝ 2 F) (pF : PeriodicXY F Lx Ly) (i : Fin 6) :
    spatialTestJet (periodicSpatialConvolution Lx Ly K F) i =
      periodicSpatialConvolution Lx Ly K (spatialTestJet F i) := by
  let conv := periodicSpatialConvolution Lx Ly K
  have h₁ : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have cX : ContDiff ℝ 1 (partialX F) :=
    (hF.fderiv_right (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)).clm_apply contDiff_const
  have cY : ContDiff ℝ 1 (partialY F) :=
    (hF.fderiv_right (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)).clm_apply contDiff_const
  have xper := periodicXY_partialX_of_contDiff_one F Lx Ly h₁ pF
  have yper := periodicXY_partialY_of_contDiff_one F Lx Ly h₁ pF
  have dx : partialX (conv F)=conv (partialX F) := funext (fun z =>
    periodicSpatialConvolution_fderiv_apply_c1 Lx Ly hx hy K F hK pK h₁ pF z (1,0) xper)
  have dy : partialY (conv F)=conv (partialY F) := funext (fun z =>
    periodicSpatialConvolution_fderiv_apply_c1 Lx Ly hx hy K F hK pK h₁ pF z (0,1) yper)
  fin_cases i
  · rfl
  · exact dx
  · exact dy
  · change partialX (partialX (conv F))=conv (partialX (partialX F))
    rw [dx]
    exact funext (fun z => periodicSpatialConvolution_fderiv_apply_c1 Lx Ly hx hy K _
      hK pK cX xper z (1,0) (periodicXY_partialX_of_contDiff_one _ Lx Ly cX xper))
  · change partialY (partialX (conv F))=conv (partialY (partialX F))
    rw [dx]
    exact funext (fun z => periodicSpatialConvolution_fderiv_apply_c1 Lx Ly hx hy K _
      hK pK cX xper z (0,1) (periodicXY_partialY_of_contDiff_one _ Lx Ly cX xper))
  · change partialY (partialY (conv F))=conv (partialY (partialY F))
    rw [dy]
    exact funext (fun z => periodicSpatialConvolution_fderiv_apply_c1 Lx Ly hx hy K _
      hK pK cY yper z (0,1) (periodicXY_partialY_of_contDiff_one _ Lx Ly cY yper))

/-- The continuous jets on the closed cell extend through its boundary
by periodic translation. Only the two neighbouring cells in each
coordinate are needed for testing short translations. -/
theorem continuousOn_periodic_enlarged_cell {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (F : ℝ × (ℝ × ℝ) → ℝ)
    (hF : ContinuousOn F (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hp : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => F (t,z)) Lx Ly) :
    ContinuousOn F (Icc 0 T ×ˢ (Icc (-Lx) (2*Lx) ×ˢ Icc (-Ly) (2*Ly))) := by
  let k (i : Fin 3) : ℤ := (i.val : ℤ)-1
  let cell (L : ℝ) (i : Fin 3) := Icc ((k i : ℝ)*L) ((k i : ℝ)*L+L)
  let S (i : Fin 3 × Fin 3) := Icc 0 T ×ˢ (cell Lx i.1 ×ˢ cell Ly i.2)
  have hc : ContinuousOn F (⋃ i, S i) := by
    refine (locallyFinite_of_finite S).continuousOn_iUnion
      (fun i => isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)) ?_
    intro i
    let shift : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
      fun w => (w.1,(w.2.1-(k i.1 : ℝ)*Lx,w.2.2-(k i.2 : ℝ)*Ly))
    have cs : Continuous shift := continuous_fst.prodMk
      ((continuous_snd.fst.sub continuous_const).prodMk (continuous_snd.snd.sub continuous_const))
    have hs : MapsTo shift (S i) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
      intro w hw
      exact ⟨hw.1,⟨sub_nonneg.mpr hw.2.1.1,sub_le_iff_le_add.mpr (by
        linarith [hw.2.1.2])⟩,⟨sub_nonneg.mpr hw.2.2.1,sub_le_iff_le_add.mpr (by
        linarith [hw.2.2.2])⟩⟩
    refine (hF.comp cs.continuousOn hs).congr ?_
    intro w hw
    have px := ((hp w.1 hw.1).1 (w.2.2-(k i.2 : ℝ)*Ly)).sub_int_mul_eq (x := w.2.1) (k i.1)
    have py := ((hp w.1 hw.1).2 w.2.1).sub_int_mul_eq (x := w.2.2) (k i.2)
    exact (px.trans py).symm
  have cover (L : ℝ) (hL : 0 < L) (x : ℝ) (h : x ∈ Icc (-L) (2*L)) :
      ∃ i, x ∈ cell L i := by
    by_cases h0 : x ≤ 0
    · exact ⟨0,by norm_num [cell,k]; exact ⟨h.1,by linarith⟩⟩
    by_cases h1 : x ≤ L
    · exact ⟨1,by norm_num [cell,k]; exact ⟨by linarith,h1⟩⟩
    · exact ⟨2,by norm_num [cell,k]; exact ⟨by linarith,by linarith [h.2]⟩⟩
  apply hc.mono
  intro w hw
  obtain ⟨i,hi⟩ := cover Lx hx w.2.1 hw.2.1
  obtain ⟨j,hj⟩ := cover Ly hy w.2.2 hw.2.2
  exact mem_iUnion.mpr ⟨(i,j),⟨hw.1,hi,hj⟩⟩

/-- Tent convolutions approximate each jointly continuous periodic field
uniformly on the closed time cylinder. This applies to every test
derivative, including those for which no further derivatives exist. -/
theorem periodic_tent_convolution_uniform_cylinder {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (F : ℝ × (ℝ × ℝ) → ℝ)
    (hF : ContinuousOn F (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hc : ∀ t ∈ Icc 0 T, Continuous (fun z => F (t,z)))
    (hp : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => F (t,z)) Lx Ly)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ t ∈ Icc 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
      |periodicSpatialConvolution Lx Ly (periodicProductKernel Lx Ly r) (fun u => F (t,u)) z-
        F (t,z)| ≤ ε := by
  let S := Icc (0:ℝ) T ×ˢ (Icc (-Lx) (2*Lx) ×ˢ Icc (-Ly) (2*Ly))
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have he := continuousOn_periodic_enlarged_cell hx hy F hF hp
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous he) ε hε
  refine ⟨min δ (min Lx Ly), lt_min hδ (lt_min hx hy),?_⟩
  intro r hr t ht z hz
  let K := periodicProductKernel Lx Ly r
  let f := fun u => F (t,u)
  have cK := periodicProductKernel_continuous Lx Ly r
  have nK := periodicProductKernel_nonnegative Lx Ly r hx hy
  have mK := periodicProductKernel_integral Lx Ly r hx hy
  rw [periodic_convolution_difference Lx Ly hx.le hy.le K f cK (hc t ht)
    (periodicProductKernel_periodic Lx Ly r) (hp t ht) mK z]
  refine (abs_rectIntegral_le Lx Ly (fun u => K u*(f (z-u)-f z))
    (cK.mul (((hc t ht).comp (continuous_const.sub continuous_id)).sub continuous_const))).trans ?_
  have hbound : rectIntegral Lx Ly (fun x y => K (x,y)*|f (z-(x,y))-f z|) ≤ ε := by
    have h := rectIntegral_mono_on Lx Ly (fun u => K u*|f (z-u)-f z|) (fun u => ε*K u)
      (cK.mul (((hc t ht).comp (continuous_const.sub continuous_id)).sub continuous_const).abs)
      (continuous_const.mul cK) (by
        intro u _
        by_cases hxu : r ≤ ‖(u.1 : AddCircle Lx)‖
        · have hzK : K u=0 := by
            dsimp [K,periodicProductKernel]
            rw [periodicTentKernel_eq_zero Lx r hr.1 u.1 hxu,zero_mul]
          simp [hzK]
        by_cases hyu : r ≤ ‖(u.2 : AddCircle Ly)‖
        · have hzK : K u=0 := by
            dsimp [K,periodicProductKernel]
            rw [periodicTentKernel_eq_zero Ly r hr.1 u.2 hyu,mul_zero]
          simp [hzK]
        let x := wrappedCoordinate Lx (-u.1)
        let y := wrappedCoordinate Ly (-u.2)
        have hxt : |x| < r := by simpa [x,wrappedCoordinate_abs] using lt_of_not_ge hxu
        have hyt : |y| < r := by simpa [y,wrappedCoordinate_abs] using lt_of_not_ge hyu
        have hrδ : r < δ := hr.2.trans_le (min_le_left _ _)
        have hrx : r < Lx := hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hry : r < Ly := hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hz' : (t,z) ∈ S := ⟨ht,⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
          ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
        have hu' : (t,(z.1+x,z.2+y)) ∈ S := by
          have hax := abs_lt.mp hxt
          have hay := abs_lt.mp hyt
          exact ⟨ht,⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
            ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
        have hdist : dist (t,(z.1+x,z.2+y)) (t,z) < δ := by
          rw [Prod.dist_eq,Prod.dist_eq]
          simpa only [dist_self,Real.dist_eq,add_sub_cancel_left,max_lt_iff] using
            ⟨hδ,(hxt.trans hrδ),(hyt.trans hrδ)⟩
        have hh := hmod _ hu' _ hz' hdist
        rw [Real.dist_eq] at hh
        have htr := periodicXY_translation_wrapped f Lx Ly (hp t ht) z (-u)
        change f (z.1+ -u.1,z.2+ -u.2)=f (z.1+x,z.2+y) at htr
        rw [← sub_eq_add_neg,← sub_eq_add_neg] at htr
        change f (z-u)=f (z.1+x,z.2+y) at htr
        rw [htr,mul_comm ε]
        exact mul_le_mul_of_nonneg_left hh.le (nK u))
    rwa [rectIntegral_const_mul,mK,mul_one] at h
  have habs : (fun x y => |K (x,y)*(f (z-(x,y))-f z)|) =
      fun x y => K (x,y)*|f (z-(x,y))-f z| := by
    funext x y
    rw [abs_mul,abs_of_nonneg (nK (x,y))]
  rwa [habs]

/-- The same finite Fourier kernel approximates a finite family of
continuous fields uniformly in time and space. In particular it can be
chosen for the value, the time derivative and all the spatial jets. -/
theorem periodic_fourier_convolution_uniform_family {ι : Type*} [Fintype ι] [Nonempty ι]
    {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (F : ι → ℝ × (ℝ × ℝ) → ℝ)
    (hF : ∀ i, ContinuousOn (F i) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hc : ∀ i t, t ∈ Icc 0 T → Continuous (fun z => F i (t,z)))
    (hp : ∀ i t, t ∈ Icc 0 T → PeriodicXY (fun z => F i (t,z)) Lx Ly)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : (Fin 2 → ℤ) →₀ ℂ, ∀ i t, t ∈ Icc 0 T →
      ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
      |fourierSpatialFilter Lx Ly a (fun u => F i (t,u)) z-F i (t,z)| ≤ ε := by
  classical
  have hex (i : ι) := periodic_tent_convolution_uniform_cylinder hx hy (F i)
    (hF i) (hc i) (hp i) (show 0 < ε/2 by positivity)
  choose R hR htent using hex
  let radii := Finset.univ.image R
  have hne : radii.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨R i,Finset.mem_image_of_mem R (Finset.mem_univ i)⟩
  let r := radii.min' hne/2
  have hmin : 0 < radii.min' hne := by
    have hm := Finset.min'_mem radii hne
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    rw [← hi]
    exact hR i
  have hr : 0 < r := by positivity
  have hrR (i : ι) : r < R i :=
    (half_lt_self hmin).trans_le (Finset.min'_le radii _ (Finset.mem_image_of_mem R (Finset.mem_univ i)))
  have hb (i : ι) := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn (hF i)
  choose B hB using hb
  let M := 1+∑ i, |B i|
  have hM : 0 < M := by
    dsimp only [M]
    positivity
  have hMb (i : ι) : B i ≤ M := by
    have hh := Finset.single_le_sum (f := fun j => |B j|)
      (fun j (_ : j ∈ Finset.univ) => abs_nonneg (B j)) (Finset.mem_univ i)
    dsimp only [M]
    linarith only [hh,le_abs_self (B i)]
  have hglob (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) (z : ℝ × ℝ) : |F i (t,z)| ≤ M := by
    let x := scalarCellRepresentative Lx ((z.1/Lx : ℝ) : UnitAddCircle)
    let y := scalarCellRepresentative Ly ((z.2/Ly : ℝ) : UnitAddCircle)
    have hrep : F i (t,(x,y)) = F i (t,z) :=
      (scalar_periodic_representative Lx hx (fun v => F i (t,(v,y))) ((hp i t ht).1 y) z.1).trans
        (scalar_periodic_representative Ly hy (fun v => F i (t,(z.1,v))) ((hp i t ht).2 z.1) z.2)
    rw [← hrep]
    exact (hB i (t,(x,y)) ⟨ht,scalarCellRepresentative_mem Lx hx _,scalarCellRepresentative_mem Ly hy _⟩).trans
      (hMb i)
  let K := periodicProductKernel Lx Ly r
  let δ := ε/(2*(Lx*Ly*M))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨a,ha⟩ := periodic_test_real_polynomial_dense Lx Ly hx hy K
    (periodicProductKernel_continuous Lx Ly r) (periodicProductKernel_periodic Lx Ly r) δ hδ
  refine ⟨a,?_⟩
  intro i t ht z hz
  have hconv := convolution_uniform_kernel_test_error Lx Ly hx.le hy.le
    (realFourierPolynomial Lx Ly a) K (fun u => F i (t,u))
    (realFourierPolynomial_smooth Lx Ly a).continuous
    (periodicProductKernel_continuous Lx Ly r) (hc i t ht) M δ hM.le
    (hglob i t ht) (fun u => (ha u).le) z
  have hh := htent i r ⟨hr,hrR i⟩ t ht z hz
  rw [fourierSpatialFilter_eq_convolution]
  refine (abs_sub_le _ _ _).trans ((add_le_add hconv hh).trans_eq ?_)
  dsimp only [δ]
  field_simp [hx.ne',hy.ne',hM.ne']
  ring

end LSV
