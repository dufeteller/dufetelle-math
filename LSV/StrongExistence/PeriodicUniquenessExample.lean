/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition157
import LSV.FiniteCoordinateFisherDual
import LSV.TorusInitialLaw
import LSV.CenteredIdentity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The unit-torus comparison density of Example 15.9. -/

open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
namespace LSV

/-- The nonconstant variance of Example 15.9. -/
def uniquenessExampleVariance (y : ℝ) : ℝ :=
  1+(1/20)*Real.cos (2*Real.pi*y)

theorem uniquenessExampleVariance_bounds (y : ℝ) :
    uniquenessExampleVariance y ∈ Icc (1-1/20) (1+1/20) := by
  unfold uniquenessExampleVariance
  constructor
  · linarith only [Real.neg_one_le_cos (2*Real.pi*y)]
  · linarith only [Real.cos_le_one (2*Real.pi*y)]

theorem uniquenessExampleVariance_nonconstant :
    uniquenessExampleVariance 0 ≠ uniquenessExampleVariance (1/2) := by
  unfold uniquenessExampleVariance
  rw [show 2*Real.pi*(1/2)=Real.pi by ring]
  norm_num

def uniquenessExampleData (a η : ℝ) (ha : 0 < a) (hη : 0 < η) : TorusLSVData where
  Lx := 1
  Ly := 1
  hLx := zero_lt_one
  hLy := zero_lt_one
  p := fun _ => 1
  V := fun z => uniquenessExampleVariance z.2
  rho := fun _ => 0
  a := fun _ => a
  eta := fun _ => η
  b := fun _ => 0
  sp := contDiff_const
  sV := by unfold uniquenessExampleVariance; fun_prop
  srho := contDiff_const
  sa := contDiff_const
  seta := contDiff_const
  sb := contDiff_const
  pp := fun _ => zero_lt_one
  pV := fun z => (by norm_num : 0 < (1-1/20:ℝ)).trans_le (uniquenessExampleVariance_bounds z.2).1
  pa := fun _ => ha
  peta := fun _ => hη
  per_p := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  per_V := ⟨fun _ _ => rfl,fun _ y => by
    change uniquenessExampleVariance (y+1) = uniquenessExampleVariance y
    unfold uniquenessExampleVariance
    rw [show 2*Real.pi*(y+1)=2*Real.pi*y+2*Real.pi by ring,Real.cos_add_two_pi]⟩
  per_rho := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  per_a := fun _ => rfl
  per_eta := fun _ => rfl
  per_b := fun _ => rfl

/-- Example 15.9 solves the stationary periodic equation, has both marginal
and conditional moment equal to one, and has zero price derivative. -/
theorem uniquenessExample_stationary (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    let d := uniquenessExampleData a η ha hη
    (∀ x, d.q x=1) ∧ (∀ x, d.M x=1) ∧
      (∀ z, partialX d.p z=0) ∧ (∀ z, d.operator z=0) := by
  intro d
  have hq (x : ℝ) : d.q x=1 := by
    change (∫ y in Icc (0:ℝ) 1, (1:ℝ))=1
    simp
  have hcos : (∫ y in Icc (0:ℝ) 1, Real.cos (2*Real.pi*y))=0 := by
    let F := fun y : ℝ => Real.sin (2*Real.pi*y)/(2*Real.pi)
    have hπ : 2*Real.pi ≠ 0 := by positivity
    have dF (y : ℝ) : HasDerivAt F (Real.cos (2*Real.pi*y)) y := by
      have hh := ((((hasDerivAt_id y).const_mul (2*Real.pi)).sin).div_const (2*Real.pi))
      convert hh using 1 <;> try rfl
      simp only [id_eq,mul_one,mul_div_cancel_right₀ _ hπ]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun y _ => dF y)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at h
    simpa [F] using h
  have hM (x : ℝ) : d.M x=1 := by
    unfold TorusLSVData.M
    rw [hq,div_one]
    change (∫ y in Icc (0:ℝ) 1, uniquenessExampleVariance y*1)=1
    simp only [mul_one,uniquenessExampleVariance]
    have hI : IntegrableOn (fun y => (1/20:ℝ)*Real.cos (2*Real.pi*y)) (Icc 0 1) :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).integrableOn_Icc
    rw [integral_add (integrable_const _) hI,integral_const_mul,hcos]
    simp
  have xconst (c : ℝ) : partialX (fun _ : ℝ × ℝ => c) = fun _ => 0 := by
    funext z
    exact (smooth_slice_derivative_x _ contDiff_const z.1 z.2).unique (hasDerivAt_const z.1 c)
  have yconst (c : ℝ) : partialY (fun _ : ℝ × ℝ => c) = fun _ => 0 := by
    funext z
    exact (smooth_slice_derivative_y _ contDiff_const z.1 z.2).unique (hasDerivAt_const z.2 c)
  have eP : d.P = fun z => a*uniquenessExampleVariance z.2 := by
    funext z
    unfold TorusLSVData.P TorusLSVData.aw TorusLSVData.w
    rw [hM]
    change a*(uniquenessExampleVariance z.2/1)*1=_
    simp
  have dxP : partialX d.P = fun _ => 0 := by
    rw [eP]
    funext z
    exact (smooth_slice_derivative_x _ (by unfold uniquenessExampleVariance; fun_prop) z.1 z.2).unique
      (hasDerivAt_const z.1 (a*uniquenessExampleVariance z.2))
  have eH : d.H = fun _ => η^2 := by funext z; change η^2*1=_; rw [mul_one]
  have eC : d.C0 = fun _ => 0 := by
    funext z
    unfold TorusLSVData.C0
    change 0*η*Real.sqrt (d.aw z)*1=0
    simp
  have eJ : d.J = fun _ => 0 := by funext z; change 0*(1:ℝ)=0; norm_num
  refine ⟨hq,hM,fun z => congrFun (xconst 1) z,?_⟩
  rintro ⟨x,y⟩
  rw [d.operator_fokker_planck,dxP,eH,eC,eJ,xconst,yconst,yconst,xconst,yconst]
  ring

theorem uniquenessExample_coercivity :
    (1-(1/20:ℝ))/(1+1/20)-(1+1/20)*(1/20)*2*Real.sqrt 1/(1-1/20)^2 > 78/100 := by
  norm_num


/-- The stationary density in Example 15.9 satisfies the distributional
equation on every finite horizon. -/
theorem uniquenessExample_forward (T a η : ℝ) (hT : 0 < T) (ha : 0 < a) (hη : 0 < η) :
    CommonMarginal.TestsForwardDensity T 1 1 (fun _ => a) (fun _ => η^2)
      (fun _ => 0) (fun ty => uniquenessExampleVariance ty.2) (fun _ => 1) := by
  intro φ hφ hp β hβ
  let d := uniquenessExampleData a η ha hη
  obtain ⟨hq,hM,_,hop⟩ := uniquenessExample_stationary a η ha hη
  have hp' : PeriodicXY φ d.Lx d.Ly := hp
  have hpair := d.operator_test_pairing φ hφ hp'
  have pg (t : ℝ) (z : ℝ × ℝ) :
      CommonMarginal.calibratedDensityFlux 1 (fun ty => uniquenessExampleVariance ty.2)
          (fun _ => 1) t z = uniquenessExampleVariance z.2 := by
    change uniquenessExampleVariance z.2*1/((∫ y in Icc (0:ℝ) 1, uniquenessExampleVariance y*1)/
      (∫ _ in Icc (0:ℝ) 1, (1:ℝ))) = uniquenessExampleVariance z.2
    have hh : (∫ y in Icc (0:ℝ) 1, uniquenessExampleVariance y*1)/
        (∫ _ in Icc (0:ℝ) 1, (1:ℝ))=1 := hM z.1
    rw [hh,mul_one,div_one]
  let F : ℝ × ℝ → ℝ := fun z => uniquenessExampleVariance z.2*a*
    (partialX (partialX φ) z-partialX φ z)+η^2*partialY (partialY φ) z
  have hF : Continuous F := by
    have hv : Continuous uniquenessExampleVariance := by unfold uniquenessExampleVariance; fun_prop
    have hx := (smooth_partialX _ hφ).continuous
    have hxx := (smooth_partialX _ (smooth_partialX _ hφ)).continuous
    have hyy := (smooth_partialY _ (smooth_partialY _ hφ)).continuous
    exact (((hv.comp continuous_snd).mul continuous_const).mul (hxx.sub hx)).add (continuous_const.mul hyy)
  have he (z : ℝ × ℝ) :
      (partialX (partialX φ) z-partialX φ z)/2*d.P z+
      partialY (partialX φ) z*d.C0 z+
      partialY (partialY φ) z/2*d.H z+partialY φ z*d.J z=F z/2 := by
    unfold TorusLSVData.P TorusLSVData.C0 TorusLSVData.H TorusLSVData.J TorusLSVData.aw TorusLSVData.w
    rw [hM]
    change (partialX (partialX φ) z-partialX φ z)/2*(a*(uniquenessExampleVariance z.2/1)*1)+
      partialY (partialX φ) z*(0*η*_*1)+partialY (partialY φ) z/2*(η^2*1)+
      partialY φ z*(0*1)=F z/2
    dsimp [F]
    ring
  have hz (z : ℝ × ℝ) : d.operator z = 0 := hop z
  simp only [hz,mul_zero,he,rectIntegral,integral_zero] at hpair
  simp only [div_eq_mul_inv,integral_mul_const] at hpair
  have h0 : (∫ z, F z ∂rectangleMeasure 1 1) = 0 := by
    unfold rectangleMeasure
    rw [← rectIntegral_eq_product_integral 1 1 F hF]
    change (∫ x in Icc 0 d.Lx, ∫ y in Icc 0 d.Ly, F (x,y)) = 0
    linarith only [hpair]
  have hzero (t : ℝ) :
      (∫ z, CommonMarginal.calibratedDensityFlux 1 (fun ty => uniquenessExampleVariance ty.2)
        (fun _ => 1) t z*a*(partialX (partialX φ) z-partialX φ z)+
        η^2*partialY (partialY φ) z ∂rectangleMeasure 1 1) = 0 := by
    simpa only [pg,F] using h0
  have hend (t : ℝ) (ht : t ∉ Ioo 0 T) : β t=0 :=
    Function.notMem_support.mp (fun h => ht (hβ (subset_tsupport _ h)))
  have htzero : (∫ t, deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T)=0 := by
    unfold activeTimeMeasure
    rw [← intervalIntegral.integral_of_le hT.le]
    have hd := β.property.1.continuous_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (β.property.1.differentiable (by simp) t).hasDerivAt) (hd.intervalIntegrable _ _),
      hend T (by simp), hend 0 (by simp),sub_self]
  change (∫ t, deriv (β : ℝ → ℝ) t*(∫ z, 1*φ z ∂rectangleMeasure 1 1)+
    (β t/2)*(∫ z, CommonMarginal.calibratedDensityFlux 1 (fun ty => uniquenessExampleVariance ty.2)
      (fun _ => 1) t z*a*(partialX (partialX φ) z-partialX φ z)+
      1*(η^2*partialY (partialY φ) z+2*0*partialY φ z) ∂rectangleMeasure 1 1)
    ∂activeTimeMeasure T)=0
  simp only [mul_zero,zero_mul,add_zero,one_mul]
  simp only [hzero,mul_zero,add_zero,integral_mul_const,htzero,zero_mul]


private theorem uniquenessExample_weak_constant (T : ℝ) (i : Fin 2) :
    HasPeriodicSpaceTimeWeakDerivative T 1 1 (fun _ => 1) (fun _ => 0) (coordinateVector i) := by
  refine ⟨integrable_const _,integrable_const _,?_⟩
  intro φ
  let D := periodicTimeTestDerivative 1 1 (coordinateVector i) φ
  have hD : Integrable D (activeRectMeasure T 1 1) := by
    simpa only [one_mul] using periodicTimeTest_product_integrable T 1 1 (fun _ => 1)
      (integrable_const 1) D (periodicTimeTest_derivative_continuous φ (coordinateVector i))
  have hz (t : ℝ) : (∫ z, D (t,z) ∂rectangleMeasure 1 1)=0 := by
    let ψ := fun z => φ (t,z)
    have hψ := periodicTimeTest_smooth_slice φ t
    have hc := coordinateDerivative_continuous i ψ hψ
    simp_rw [show ∀ z, D (t,z)=coordinateDerivative i ψ z from periodicTimeTest_coordinate_slice φ i t]
    rw [rectangleMeasure,← rectIntegral_eq_product_integral 1 1 _ hc]
    by_cases h : i=0
    · simp only [coordinateDerivative,h,ite_true]
      have hh := smooth_rect_ibp_x 1 1 zero_lt_one (fun _ => 1) ψ contDiff_const hψ
        (⟨fun _ _ => rfl,fun _ _ => rfl⟩ : PeriodicXY (fun _ => 1) 1 1) (φ.property.2 t)
      have hd : partialX (fun _ => (1:ℝ))=fun _ => 0 := by
        funext z
        exact (smooth_slice_derivative_x _ contDiff_const z.1 z.2).unique (hasDerivAt_const z.1 1)
      simpa only [hd,one_mul,zero_mul,rectIntegral,integral_zero,neg_zero] using hh
    · simp only [coordinateDerivative,h,ite_false]
      have hh := smooth_rect_ibp_y 1 1 zero_lt_one (fun _ => 1) ψ contDiff_const hψ
        (⟨fun _ _ => rfl,fun _ _ => rfl⟩ : PeriodicXY (fun _ => 1) 1 1) (φ.property.2 t)
      have hd : partialY (fun _ => (1:ℝ))=fun _ => 0 := by
        funext z
        exact (smooth_slice_derivative_y _ contDiff_const z.1 z.2).unique (hasDerivAt_const z.2 1)
      simpa only [hd,one_mul,zero_mul,rectIntegral,integral_zero,neg_zero] using hh
  simp only [zero_mul,one_mul,integral_zero]
  change 0=-(∫ w, D w ∂(activeTimeMeasure T).prod (rectangleMeasure 1 1))
  rw [integral_prod _ hD]
  simp only [hz,integral_zero,neg_zero]

/-- The probability law of the uniform density on the unit torus. -/
def uniquenessExampleLaw : ProbabilityMeasure (UnitAddTorus (Fin 2)) :=
  let μ := (rectangleMeasure 1 1).withDensity (fun _ => ENNReal.ofReal 1)
  have hμ : IsProbabilityMeasure μ := by
    apply withDensity_probability _ _ (integrable_const 1) (ae_of_all _ (fun _ => zero_le_one))
    simp only [integral_const,smul_eq_mul,mul_one]
    rw [rectangleMeasure, ← univ_prod_univ, measureReal_prod_prod]
    norm_num [measureReal_def,Real.volume_Icc]
  ProbabilityMeasure.map ⟨μ,hμ⟩ (normalizedTorusPoint 1 1)

/-- The book's stationary comparison solution includes its probability
curve and the actual periodic weak derivatives, both zero. -/
def uniquenessExampleSolution (T a η : ℝ) (hT : 0 < T) (ha : 0 < a) (hη : 0 < η) :
    CommonMarginal.PeriodicDensitySolution T 1 1 (fun _ => a) (fun _ => η^2)
      (fun _ => 0) (fun ty => uniquenessExampleVariance ty.2) where
  p := fun _ => 1
  x := fun _ => 0
  y := fun _ => 0
  law := fun _ => uniquenessExampleLaw
  p_L2 := memLp_const _
  x_L2 := memLp_const _
  y_L2 := memLp_const _
  dx := uniquenessExample_weak_constant T 0
  dy := uniquenessExample_weak_constant T 1
  nonnegative := ae_of_all _ (fun _ => zero_le_one)
  narrow := continuousOn_const
  occupation := ae_of_all _ (fun _ => rfl)
  forward := uniquenessExample_forward T a η hT ha hη


/-- Proposition 15.7 excludes a second solution in the comparison class
(P=2) of Example 15.9 with the same uniform initial law. -/
theorem uniquenessExample_unique (T a η : ℝ) (hT : 0 < T) (ha : 0 < a) (hη : 0 < η)
    (S : CommonMarginal.PeriodicDensitySolution T 1 1 (fun _ => a) (fun _ => η^2)
      (fun _ => 0) (fun ty => uniquenessExampleVariance ty.2))
    (h₀ : S.law 0 = uniquenessExampleLaw)
    (hcond : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1),
      (∫ y in Icc (0:ℝ) 1, (S.p (t,(x,y))/CommonMarginal.priceMarginalDensity 1 S.p t x)^2) ≤ 2^2) :
    S.p =ᵐ[activeRectMeasure T 1 1] (fun _ => 1) ∧
      EqOn S.law (fun _ => uniquenessExampleLaw) (Icc 0 T) := by
  let d : SmoothPeriodicScalarInput :=
    ⟨T,hT,1,zero_lt_one,fun _ => a,contDiff_const,fun _ => ha,fun _ _ => rfl,
      fun _ => 1,contDiff_const,fun _ => zero_lt_one,fun _ => rfl,by simp⟩
  let s : ℝ × ℝ → ℝ := fun _ => η^2
  let b : ℝ × ℝ → ℝ := fun _ => 0
  let v : ℝ × ℝ → ℝ := fun ty => uniquenessExampleVariance ty.2
  let U := uniquenessExampleSolution T a η hT ha hη
  let W := ({S,U} : Set (CommonMarginal.PeriodicDensitySolution T 1 1 (fun _ => a) s b v))
  have hv : Measurable v := by
    have hc : Continuous uniquenessExampleVariance := by unfold uniquenessExampleVariance; fun_prop
    exact hc.measurable.comp measurable_snd
  have hb : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ y ∂volume.restrict (Icc (0:ℝ) 1),
      v (t,y) ∈ Icc (1-1/20) (1+1/20) :=
    ae_of_all _ (fun _ => ae_of_all _ uniquenessExampleVariance_bounds)
  have hlo : ∀ t ∈ Icc 0 d.T, ∀ x ∈ Icc 0 d.L, a ≤ d.a (t,x) := fun _ _ _ _ => le_rfl
  have hi (R : CommonMarginal.PeriodicDensitySolution T 1 1 (fun _ => a) s b v)
      (hR : R ∈ W) :
      (R.law 0 : Measure _) = ((rectangleMeasure d.L 1).withDensity
        (fun _ => ENNReal.ofReal 1)).map (normalizedTorusPoint d.L 1) := by
    change R ∈ ({S,U} : Set _) at hR
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hR : R = S ∨ R = U) with rfl | rfl
    · rw [h₀]
      rfl
    · rfl
  have hr : ∀ᵐ x ∂volume.restrict (Icc 0 d.L), (∫ _ in Icc (0:ℝ) 1, (1:ℝ))=d.r x :=
    ae_of_all _ (fun x => by change _=(1:ℝ); simp)
  have he (R : CommonMarginal.PeriodicDensitySolution T 1 1 (fun _ => a) s b v) (hR : R ∈ W) :=
    CommonMarginal.projected_marginal_eq_classical d zero_lt_one (by norm_num : (1/20:ℝ)<1) ha hlo
      s b v hv hb R (fun _ => 1) (integrable_const _) (ae_of_all _ (fun _ => zero_le_one)) (hi R hR) hr
  have hh (R : CommonMarginal.PeriodicDensitySolution T 1 1 (fun _ => a) s b v) (hR : R ∈ W) :
      ∀ᵐ t ∂activeTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
        (∫ y in Icc (0:ℝ) 1, (R.p (t,(x,y))/d.classicalDensity.jet 0 (t,x))^2) ≤ 2^2 := by
    have h := he R hR
    change R ∈ ({S,U} : Set _) at hR
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hR : R = S ∨ R = U) with rfl | rfl
    · filter_upwards [h,hcond] with t ht hc
      filter_upwards [ht,hc] with x hx h'
      rwa [← hx.1]
    · filter_upwards [h] with t ht
      filter_upwards [ht] with x hx
      rw [← hx.1]
      change (∫ y in Icc (0:ℝ) 1, ((1:ℝ)/(∫ _ in Icc (0:ℝ) 1, (1:ℝ)))^2) ≤ 2^2
      norm_num [Real.volume_Icc]
  have hc : 0 < (1-(1/20:ℝ))/(1+1/20)-(1+1/20)*(1/20)*2*Real.sqrt 1/(1-1/20)^2 :=
    lt_trans (by norm_num) uniquenessExample_coercivity
  have hg : ∀ᵐ t ∂activeTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
      Real.sqrt (∫ y in Icc (0:ℝ) 1, (U.x (t,(x,y)))^2) ≤ (0:ℝ) :=
    ae_of_all _ (fun t => ae_of_all _ (fun x => by
      change Real.sqrt (∫ _ in Icc (0:ℝ) 1, (0:ℝ)^2) ≤ (0:ℝ)
      simp))
  exact CommonMarginal.proposition157 d zero_lt_one (by norm_num : (0:ℝ) ≤ 1/20)
    (by norm_num) (by norm_num) ha hη hc hlo (fun _ => η) b v contDiff_const contDiff_const
    (fun _ _ => rfl) (fun _ _ _ _ => le_rfl) hv hb S U
    (fun _ => 1) (memLp_const _) (ae_of_all _ (fun _ => zero_le_one)) hi hr hh
    (fun _ => 0) (memLp_const _) hg

end LSV
