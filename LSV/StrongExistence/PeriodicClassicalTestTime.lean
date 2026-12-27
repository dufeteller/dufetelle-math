/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.SpatialC2JetLinearity
import LSV.StrongExistence.ClassicalRelativeEntropyTime
import LSV.StrongExistence.PeriodicClassicalTestConvolution

/-! Time differentiation of spatially averaged tests on the closed
cylinder. It uses neither mixed time-space derivatives nor an extension
of the solution past the time endpoints. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV

/-- The time-dependent coefficients of the finite Fourier test inherit the
genuine time derivative of the original classical test on the cylinder. -/
theorem hasDerivAt_densityTestPairing_in_time {T Lx Ly t : ℝ}
    (F D : ℝ × (ℝ × ℝ) → ℝ) (ψ : ℝ × ℝ → ℝ) (hψ : Continuous ψ)
    (ht : t ∈ Ioo 0 T)
    (hF : ContinuousOn F (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hD : ContinuousOn D (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hFs : ∀ s ∈ Icc 0 T, Continuous (fun z => F (s,z)))
    (hDs : ∀ s ∈ Icc 0 T, Continuous (fun z => D (s,z)))
    (hd : ∀ s ∈ Ioo 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, HasDerivAt (fun v => F (v,z)) (D (s,z)) s) :
    HasDerivAt (fun s => densityTestPairing Lx Ly (fun z => F (s,z)) ψ)
      (densityTestPairing Lx Ly (fun z => D (t,z)) ψ) t := by
  obtain ⟨l,hl₀,hlt⟩ := exists_between ht.1
  obtain ⟨r,htr,hrT⟩ := exists_between ht.2
  have sub : Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly) ⊆ Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly) :=
    fun z hz => ⟨⟨hl₀.le.trans hz.1.1,hz.1.2.trans hrT.le⟩,hz.2⟩
  have hψc : Continuous (fun w : ℝ × (ℝ × ℝ) => ψ w.2) := hψ.comp continuous_snd
  have h := hasDerivAt_integral_rectangle_local
    (fun w => F w*ψ w.2) (fun w => D w*ψ w.2) hlt htr
    ((hF.mul hψc.continuousOn).mono sub) ((hD.mul hψc.continuousOn).mono sub)
    (fun s hs z hz => (hd s ⟨hl₀.trans_le hs.1,hs.2.trans_lt hrT⟩ z hz).mul_const (ψ z))
  have hD₀ : (∫ z, D (t,z)*ψ z ∂rectangleMeasure Lx Ly) =
      densityTestPairing Lx Ly (fun z => D (t,z)) ψ :=
    (rectIntegral_eq_product_integral Lx Ly _ ((hDs t (Ioo_subset_Icc_self ht)).mul hψ)).symm
  rw [← hD₀]
  apply h.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact rectIntegral_eq_product_integral Lx Ly _ ((hFs s hs).mul hψ)

/-- Differentiation commutes with the finite Fourier filter applied only in
space. -/
theorem hasDerivAt_fourierSpatialFilter_in_time {T Lx Ly t : ℝ}
    (a : (Fin 2 → ℤ) →₀ ℂ) (F D : ℝ × (ℝ × ℝ) → ℝ) (z : ℝ × ℝ)
    (ht : t ∈ Ioo 0 T)
    (hF : ContinuousOn F (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hD : ContinuousOn D (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hFs : ∀ s ∈ Icc 0 T, Continuous (fun z => F (s,z)))
    (hDs : ∀ s ∈ Icc 0 T, Continuous (fun z => D (s,z)))
    (hd : ∀ s ∈ Ioo 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, HasDerivAt (fun v => F (v,z)) (D (s,z)) s) :
    HasDerivAt (fun s => fourierSpatialFilter Lx Ly a (fun u => F (s,u)) z)
      (fourierSpatialFilter Lx Ly a (fun u => D (t,u)) z) t :=
  hasDerivAt_densityTestPairing_in_time F D (fun u => realFourierPolynomial Lx Ly a (z-u))
    ((realFourierPolynomial_smooth Lx Ly a).continuous.comp (continuous_const.sub continuous_id))
    ht hF hD hFs hDs hd

/-- The moments of the two classical test fields are continuous on
the closed time interval. -/
theorem continuousOn_densityTestPairing_in_time {T Lx Ly : ℝ} (hT : 0 ≤ T)
    (hx : 0 ≤ Lx) (hy : 0 ≤ Ly) (F : ℝ × (ℝ × ℝ) → ℝ)
    (ψ : ℝ × ℝ → ℝ) (hψ : Continuous ψ)
    (hF : ContinuousOn F (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly))) :
    ContinuousOn (fun s => densityTestPairing Lx Ly (fun z => F (s,z)) ψ) (Icc 0 T) := by
  let G := fun w : ℝ × (ℝ × ℝ) => F w*ψ w.2
  have hc : ContinuousOn G (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) :=
    hF.mul (hψ.comp continuous_snd).continuousOn
  exact continuousOn_integral_price_interval T Lx hT hx _
    (continuousOn_marginal_cylinder hT hx hy G hc)

/-- Extend a continuously differentiable time multiplier on [0,T] to a
globally Lipschitz C¹ multiplier. The extension and its derivative agree
at the endpoints as well as in the interior. -/
theorem exists_closed_time_c1_extension {T : ℝ} (hT : 0 ≤ T) (F D : ℝ → ℝ)
    (hF : ContinuousOn F (Icc 0 T)) (hD : ContinuousOn D (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt F (D t) t) :
    ∃ (f g : ℝ → ℝ) (C : NNReal), LipschitzWith C f ∧ Continuous g ∧
      (∀ t, HasDerivAt f (g t) t) ∧ EqOn f F (Icc 0 T) ∧ EqOn g D (Icc 0 T) := by
  let c := fun t : ℝ => max 0 (min t T)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hm (t : ℝ) : c t ∈ Icc 0 T := ⟨le_max_left _ _,max_le hT (min_le_right _ _)⟩
  let g := D ∘ c
  have hg : Continuous g := hD.comp_continuous hc hm
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : g t = D t := by
    simp [g,c,min_eq_left ht.2,max_eq_right ht.1]
  let f := fun t : ℝ => F 0+∫ s in 0..t, g s
  have hdf (t : ℝ) : HasDerivAt f (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add (F 0)
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hdf x).continuousAt)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  have hlip : LipschitzWith ⟨max B 0,le_max_right _ _⟩ f := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hdf t).differentiableAt)
    intro t
    change ‖deriv f t‖ ≤ max B 0
    rw [(hdf t).deriv]
    exact (hB (c t) (hm t)).trans (le_max_left _ _)
  let H := fun t => f t-F t
  have cH : ContinuousOn H (Icc 0 T) := hf.continuousOn.sub hF
  have hdiff (t : ℝ) (ht : t ∈ interior (Icc 0 T)) : HasDerivAt H 0 t := by
    rw [interior_Icc] at ht
    change HasDerivAt (f-F) 0 t
    simpa only [he t (Ioo_subset_Icc_self ht),sub_self] using (hdf t).sub (hd t ht)
  have hmono : MonotoneOn H (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T) cH
      (fun t ht => (hdiff t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hdiff t ht).deriv])
  have hanti : AntitoneOn H (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) cH
      (fun t ht => (hdiff t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hdiff t ht).deriv])
  have h₀ : H 0=0 := by simp [H,f]
  refine ⟨f,g,_,hlip,hg,hdf,?_,he⟩
  intro t ht
  have ht₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hh : H t = H 0 := le_antisymm (hanti ht₀ ht ht.1) (hmono ht₀ ht ht.1)
  exact sub_eq_zero.mp (hh.trans h₀)

/-- The spatial outputs of a finite Fourier filter are smooth periodic
tests, just as its input basis functions are. -/
theorem fourierFilterOutputs_regular (Lx Ly : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (a : (Fin 2 → ℤ) →₀ ℂ) (i : (Fin 2 → ℤ) × Bool) :
    ContDiff ℝ ∞ (fourierFilterOutputs Lx Ly a i) ∧
      PeriodicXY (fourierFilterOutputs Lx Ly a i) Lx Ly := by
  have hs := realFourier_sin_periodic Lx Ly hx hy (i.1 0) (i.1 1)
  have hc := realFourier_cos_periodic Lx Ly hx hy (i.1 0) (i.1 1)
  unfold fourierFilterOutputs
  split
  · refine ⟨(contDiff_const.mul (realFourierMode_smooth _ _ _ _ _)).add
      (contDiff_const.mul (realFourierMode_smooth _ _ _ _ _)),?_⟩
    constructor
    · intro y x
      exact congrArg₂ (fun u v : ℝ => (a i.1).re*u+(a i.1).im*v) (hs.1 y x) (hc.1 y x)
    · intro x y
      exact congrArg₂ (fun u v : ℝ => (a i.1).re*u+(a i.1).im*v) (hs.2 x y) (hc.2 x y)
  · refine ⟨(contDiff_const.mul (realFourierMode_smooth _ _ _ _ _)).sub
      (contDiff_const.mul (realFourierMode_smooth _ _ _ _ _)),?_⟩
    constructor
    · intro y x
      exact congrArg₂ (fun u v : ℝ => (a i.1).re*u-(a i.1).im*v) (hc.1 y x) (hs.1 y x)
    · intro x y
      exact congrArg₂ (fun u v : ℝ => (a i.1).re*u-(a i.1).im*v) (hc.2 x y) (hs.2 x y)

theorem spatialTestJet_continuous_periodic_c2 {Lx Ly : ℝ} (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hp : PeriodicXY F Lx Ly) (i : Fin 6) :
    Continuous (spatialTestJet F i) ∧ PeriodicXY (spatialTestJet F i) Lx Ly := by
  have h₁ : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have cX : ContDiff ℝ 1 (partialX F) := spatialDirectionalPartial_contDiff_one (1,0) F hF
  have cY : ContDiff ℝ 1 (partialY F) := spatialDirectionalPartial_contDiff_one (0,1) F hF
  have xper := periodicXY_partialX_of_contDiff_one F Lx Ly h₁ hp
  have yper := periodicXY_partialY_of_contDiff_one F Lx Ly h₁ hp
  fin_cases i
  · exact ⟨hF.continuous,hp⟩
  · exact ⟨cX.continuous,xper⟩
  · exact ⟨cY.continuous,yper⟩
  · exact ⟨continuous_partialX_of_contDiff_one _ cX,periodicXY_partialX_of_contDiff_one _ _ _ cX xper⟩
  · exact ⟨continuous_partialY_of_contDiff_one _ cX,periodicXY_partialY_of_contDiff_one _ _ _ cX xper⟩
  · exact ⟨continuous_partialY_of_contDiff_one _ cY,periodicXY_partialY_of_contDiff_one _ _ _ cY yper⟩

theorem spatialTestJet_c2_finset_sum {ι : Type*} (I : Finset ι) (ψ : ι → ℝ × ℝ → ℝ)
    (hψ : ∀ i, ContDiff ℝ 2 (ψ i)) (j : Fin 6) (z : ℝ × ℝ) :
    spatialTestJet (fun w => ∑ i ∈ I, ψ i w) j z = ∑ i ∈ I, spatialTestJet (ψ i) j z := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have x0 : partialX (fun _ => 0)=(fun _ => 0) := by funext x; simp [partialX]
    have y0 : partialY (fun _ => 0)=(fun _ => 0) := by funext x; simp [partialY]
    fin_cases j <;> simp [spatialTestJet,x0,y0]
  | insert i I hi hI =>
    simp only [Finset.sum_insert hi]
    rw [spatialTestJet_c2_add _ _ (hψ i) (ContDiff.sum (fun k _ => hψ k)),hI]

/-- A classical space-time test can be uniformly approximated in all
derivatives of the forward equation by admissible finite separable tests.
The same Fourier kernel is used for the time derivative and the spatial
jets, and the separated time multipliers vanish at the terminal time. -/
theorem exists_periodic_classical_test_approximation {T Lx Ly : ℝ}
    (hT : 0 ≤ T) (hx : 0 < Lx) (hy : 0 < Ly)
    (F D : ℝ × (ℝ × ℝ) → ℝ)
    (hD : ContinuousOn D (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hs : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z => F (t,z)))
    (hp : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => F (t,z)) Lx Ly)
    (hDs : ∀ t ∈ Icc 0 T, Continuous (fun z => D (t,z)) ∧ PeriodicXY (fun z => D (t,z)) Lx Ly)
    (hj : ∀ j : Fin 6, ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun u => F (w.1,u)) j w.2) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hd : ∀ t ∈ Ioo 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, HasDerivAt (fun s => F (s,z)) (D (t,z)) t)
    (hT₀ : ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, F (T,z)=0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ((Fin 2 → ℤ) × Bool))
      (ψ : ((Fin 2 → ℤ) × Bool) → ℝ × ℝ → ℝ)
      (α α' : ((Fin 2 → ℤ) × Bool) → ℝ → ℝ) (C : ((Fin 2 → ℤ) × Bool) → NNReal),
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ PeriodicXY (ψ i) Lx Ly ∧
        LipschitzWith (C i) (α i) ∧ Continuous (α' i) ∧
        (∀ t, HasDerivAt (α i) (α' i t) t) ∧ α i T=0) ∧
      (∀ t ∈ Icc 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
        |(∑ i ∈ I, α' i t*ψ i z)-D (t,z)| ≤ ε ∧
        ∀ j : Fin 6, |(∑ i ∈ I, α i t*spatialTestJet (ψ i) j z)-
          spatialTestJet (fun u => F (t,u)) j z| ≤ ε) := by
  have hF : ContinuousOn F (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := hj 0
  let G : (Fin 6 ⊕ Unit) → ℝ × (ℝ × ℝ) → ℝ :=
    Sum.elim (fun j w => spatialTestJet (fun u => F (w.1,u)) j w.2) (fun _ => D)
  have hG (i : Fin 6 ⊕ Unit) : ContinuousOn (G i) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
    cases i with
    | inl j => exact hj j
    | inr j => exact hD
  have hGs (i : Fin 6 ⊕ Unit) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Continuous (fun z => G i (t,z)) ∧ PeriodicXY (fun z => G i (t,z)) Lx Ly := by
    cases i with
    | inl j => exact spatialTestJet_continuous_periodic_c2 _ (hs t ht) (hp t ht) j
    | inr j => exact hDs t ht
  obtain ⟨a,ha⟩ := periodic_fourier_convolution_uniform_family hx hy G hG
    (fun i t ht => (hGs i t ht).1) (fun i t ht => (hGs i t ht).2) hε
  let I := a.support.product (Finset.univ : Finset Bool)
  let ψ := fourierFilterOutputs Lx Ly a
  let e (i : (Fin 2 → ℤ) × Bool) := fourierFilterTests Lx Ly i
  let f (i : (Fin 2 → ℤ) × Bool) (t : ℝ) := densityTestPairing Lx Ly (fun z => F (t,z)) (e i)
  let g (i : (Fin 2 → ℤ) × Bool) (t : ℝ) := densityTestPairing Lx Ly (fun z => D (t,z)) (e i)
  have hf i := continuousOn_densityTestPairing_in_time hT hx.le hy.le F (e i)
    (fourierFilterTests_continuous Lx Ly i) hF
  have hg i := continuousOn_densityTestPairing_in_time hT hx.le hy.le D (e i)
    (fourierFilterTests_continuous Lx Ly i) hD
  have hfd i t (ht : t ∈ Ioo 0 T) : HasDerivAt (f i) (g i t) t :=
    hasDerivAt_densityTestPairing_in_time F D (e i) (fourierFilterTests_continuous Lx Ly i)
      ht hF hD (fun t ht => (hs t ht).continuous) (fun t ht => (hDs t ht).1) hd
  choose α α' C hL hc hα he hde using
    (fun i => exists_closed_time_c1_extension hT (f i) (g i) (hf i) (hg i) (hfd i))
  have hψ i := fourierFilterOutputs_regular Lx Ly hx hy a i
  refine ⟨I,ψ,α,α',C,?_,?_⟩
  · intro i
    refine ⟨(hψ i).1,(hψ i).2,hL i,hc i,hα i,?_⟩
    rw [he i (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩)]
    change (rectIntegral Lx Ly (fun x y => F (T,(x,y))*e i (x,y)))=0
    have hw : Continuous (fun z => F (T,z)*e i z) :=
      (hs T ⟨hT,le_rfl⟩).continuous.mul (fourierFilterTests_continuous Lx Ly i)
    rw [rectIntegral_eq_product_integral Lx Ly _ hw]
    apply integral_eq_zero_of_ae
    filter_upwards [rectangleMeasure_ae_mem Lx Ly] with z hz
    change F (T,z)*e i z=0
    rw [hT₀ z hz,zero_mul]
  intro t ht z hz
  have htime : fourierSpatialFilter Lx Ly a (fun u => D (t,u)) z =
      ∑ i ∈ I, α' i t*ψ i z := by
    rw [fourierSpatialFilter_finiteRank Lx Ly a _ (hDs t ht).1 z]
    apply Finset.sum_congr rfl
    intro i hi
    change ψ i z*g i t=α' i t*ψ i z
    rw [hde i ht,mul_comm]
  refine ⟨htime ▸ ha (Sum.inr ()) t ht z hz,?_⟩
  intro j
  have hsp : fourierSpatialFilter Lx Ly a (fun u => F (t,u)) = fun w => ∑ i ∈ I, α i t*ψ i w := by
    funext w
    rw [fourierSpatialFilter_finiteRank Lx Ly a _ (hs t ht).continuous w]
    apply Finset.sum_congr rfl
    intro i hi
    change ψ i w*f i t=α i t*ψ i w
    rw [he i ht,mul_comm]
  have hjet := spatialTestJet_periodic_convolution_c2 Lx Ly hx.le hy.le (realFourierPolynomial Lx Ly a)
    (fun u => F (t,u)) (realFourierPolynomial_smooth Lx Ly a).continuous
    (realFourierPolynomial_periodic Lx Ly hx hy a) (hs t ht) (hp t ht) j
  simp only [← fourierSpatialFilter_eq_convolution] at hjet
  rw [hsp] at hjet
  have hh := congrFun hjet z
  rw [spatialTestJet_c2_finset_sum I _ (fun i => contDiff_const.mul ((hψ i).1.of_le (by simp))) j z] at hh
  simp_rw [spatialTestJet_c2_const_mul _ _ ((hψ _).1.of_le (by simp))] at hh
  rw [hh]
  exact ha (Sum.inl j) t ht z hz

end LSV
