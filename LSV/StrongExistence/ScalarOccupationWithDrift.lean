/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarMollifiedDriftEquation
import LSV.StrongExistence.ScalarResolventDriftEvolution
import LSV.ScalarDensitySelfEnergy
import LSV.ScalarMollifiedOccupationConvergence
import LSV.UniformL2MeasureDensity

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section

/-- The nonnegative smoothed variance flux paired with the smoothed law
has a uniform occupation bound, even where the variance is zero. In
particular, boundary atoms of an absorbed law need not have densities. -/
theorem scalar_measure_mollified_variance_flux_pairing_bound
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (T amax B : ℝ) (hT : 0<T)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc 0 amax ∧ |b (t,x)| ≤ B)
    (heq : HasScalarWeakEquationWithDrift q a b T)
    (n : ℕ) :
    let F := fun z : ℝ × ℝ => scalarMollifiedLawFlux n (q z.1) (fun x => a (z.1,x)) z.2
    let P := fun z : ℝ × ℝ => scalarMollifiedLaw n (q z.1) z.2
    Integrable (fun z => F z*P z) ((volume.restrict (Ioc 0 T)).prod volume) ∧
    (∫ z, F z*P z ∂((volume.restrict (Ioc 0 T)).prod volume)) ≤ 1/2+(2*amax+2*B)*T := by
  intro F P
  let Q := fun t => scalarMollifiedProbability n (q t)
  let p := fun z : ℝ × ℝ => scalarMollifiedLaw n (q z.1) z.2
  let c := fun z : ℝ × ℝ => scalarMollifiedVariance n (q z.1) (fun y => a (z.1,y)) 0 z.2
  let d := fun z : ℝ × ℝ => scalarMollifiedVariance n (q z.1) (fun y => b (z.1,y)) 0 z.2
  let C := B+amax/2
  let g := fun z : ℝ × ℝ => (d z+c z/2)*p z
  let f := fun z : ℝ × ℝ => c z*p z
  let va := fun z : ℝ × ℝ => scalarResolventTimeField (fun y => f (z.1,y)) z.2
  let vb := fun z : ℝ × ℝ => scalarResolventDriftField (fun y => g (z.1,y)) z.2
  let v := scalarResolventTimeFieldWithDrift c d p
  have hQ : Continuous Q := (scalarMollifiedProbability_continuous n).comp hq
  have hp : Measurable p := scalarMollifiedLaw_joint_measurable q hq n
  have hc : Measurable c := scalarMollifiedVariance_joint_measurable q hq a ha n 0
  have hd : Measurable d := scalarMollifiedVariance_joint_measurable q hq b hb n 0
  have hp0 (z : ℝ × ℝ) : 0≤p z := scalarMollifiedLaw_nonnegative n (q z.1) z.2
  have hmass (s : ℝ) : Integrable (fun x => p (s,x)) ∧ (∫ x,p (s,x))=1 :=
    scalarMollifiedLaw_integrable_mass n (q s)
  have hden (s : ℝ) : volume.withDensity (fun x => ENNReal.ofReal (p (s,x)))=(Q s : Measure ℝ) := rfl
  have hcb (s : ℝ) (hs : s∈Icc 0 T) (x : ℝ) : 0≤c (s,x) ∧ c (s,x)≤amax :=
    scalarMollifiedVariance_bounds n (q s) (fun y => a (s,y))
      (ha.comp (measurable_const.prodMk measurable_id)) 0 amax le_rfl (fun y => (hAB s hs y).1) x
  have hca (s : ℝ) (hs : s∈Icc 0 T) (x : ℝ) : |c (s,x)|≤amax := by
    rw [abs_of_nonneg (hcb s hs x).1]
    exact (hcb s hs x).2
  have hdb (s : ℝ) (hs : s∈Icc 0 T) (x : ℝ) : |d (s,x)| ≤ B :=
    (scalarMollifiedDrift_bounds_flux n (q s) _ (hb.comp (measurable_const.prodMk measurable_id))
      B (fun y => (hAB s hs y).2) x).1
  have he := heq.mollify ha hb (amin := 0) le_rfl hAB n
  have hp2global := scalarMollifiedLaw_spacetime_memLp_two q hq T n
  obtain ⟨hvI,_,hvP⟩ := he.resolvent_time_field hQ hc hd
    (fun s hs x => ⟨hca s hs x,hdb s hs x⟩) p hp hp0
    (ae_of_all _ hmass) (ae_of_all _ hden) hp2global
  obtain ⟨M,hM,hpbound⟩ := scalarMollifiedLaw_uniform_bound n
  have hpn (z : ℝ × ℝ) : ‖p z‖≤M := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hp0 z)]
    exact hpbound (q z.1) z.2
  have hsq (s : ℝ) : Integrable (fun x => p (s,x)^2) ∧ (∫ x,p (s,x)^2)≤M :=
    probability_density_square_bound _ (hp.comp (measurable_const.prodMk measurable_id))
      (fun x => hp0 (s,x)) (hmass s).1 (hmass s).2 M (ae_of_all _ (hpbound (q s)))
  have hp2 (s : ℝ) : MemLp (fun x => p (s,x)) 2 volume :=
    (memLp_two_iff_integrable_sq
      (hp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr (hsq s).1
  have hfi (s : ℝ) (hs : s∈Icc 0 T) : Integrable (fun x => f (s,x)) :=
    (hmass s).1.bdd_mul (hc.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hca s hs x))
  have hf0 (s : ℝ) (hs : s∈Icc 0 T) (x : ℝ) : 0≤f (s,x) :=
    mul_nonneg (hcb s hs x).1 (hp0 _)
  have hfb (s : ℝ) (hs : s∈Icc 0 T) : (∫ x,‖f (s,x)‖)≤amax := by
    have hh := integral_mono (hfi s hs).norm ((hmass s).1.const_mul amax) (fun x => by
      change ‖c (s,x)*p (s,x)‖≤amax*p (s,x)
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hp0 _)]
      exact mul_le_mul_of_nonneg_right (hca s hs x) (hp0 _))
    simpa only [integral_const_mul,(hmass s).2,mul_one] using hh
  have hf2 (s : ℝ) (hs : s∈Icc 0 T) : MemLp (fun x => f (s,x)) 2 volume := by
    apply (hp2 s).of_le_mul ((hc.mul hp).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (c := amax)
    exact ae_of_all _ (fun x => by
      change ‖c (s,x)*p (s,x)‖≤amax*‖p (s,x)‖
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hca s hs x) (norm_nonneg _))
  have hgb (s : ℝ) (hs : s∈Icc 0 T) (x : ℝ) : |d (s,x)+c (s,x)/2| ≤ C := by
    refine (abs_add_le ..).trans ?_
    rw [abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact add_le_add (hdb s hs x) (div_le_div_of_nonneg_right (hca s hs x) (by norm_num))
  have hgi (s : ℝ) (hs : s∈Icc 0 T) : Integrable (fun x => g (s,x)) :=
    (hmass s).1.bdd_mul (((hd.add (hc.div_const 2)).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (ae_of_all _ (fun x => by
        change ‖d (s,x)+c (s,x)/2‖ ≤ C
        simpa only [Real.norm_eq_abs] using hgb s hs x))
  have hgpoint (s : ℝ) (hs : s∈Icc 0 T) (x : ℝ) : ‖g (s,x)‖ ≤ C*p (s,x) := by
    change ‖(d (s,x)+c (s,x)/2)*p (s,x)‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hp0 _)]
    exact mul_le_mul_of_nonneg_right (hgb s hs x) (hp0 _)
  have hgn (s : ℝ) (hs : s∈Icc 0 T) : (∫ x,‖g (s,x)‖) ≤ C := by
    have hh := integral_mono (hgi s hs).norm ((hmass s).1.const_mul C) (hgpoint s hs)
    simpa only [integral_const_mul,(hmass s).2,mul_one] using hh
  have hvsplit (s x : ℝ) : v (s,x) = va (s,x)+vb (s,x) := rfl
  have hvi (s : ℝ) (hs : s∈Icc 0 T) : Integrable (fun x => v (s,x)) ∧ (∫ x,‖v (s,x)‖)≤amax+2*C := by
    have haI := scalarResolventTimeField_L1 _ (hfi s hs)
    have hbI := scalarResolventDriftField_L1 _ (hgi s hs)
    simp_rw [hvsplit]
    refine ⟨haI.1.add hbI.1,?_⟩
    have hh := integral_mono (haI.1.add hbI.1).norm (haI.1.norm.add hbI.1.norm)
      (fun x => norm_add_le (va (s,x)) (vb (s,x)))
    simp only [Pi.add_apply] at hh
    rw [integral_add haI.1.norm hbI.1.norm] at hh
    exact hh.trans (add_le_add (haI.2.trans (hfb s hs))
      (hbI.2.trans (mul_le_mul_of_nonneg_left (hgn s hs) (by norm_num))))
  have hchain := scalar_density_self_energy_chain Q hQ p v hp hp0 T M (amax+2*C) hT hM
    (fun s _ => (hmass s).1) (fun s _ => hden s) (fun s _ => ae_of_all _ (hpbound (q s)))
    hvI (fun s hs => (hvi s hs).1) (fun s hs => (hvi s hs).2) hvP
  have hpoint (s : ℝ) (hs : s∈Icc 0 T) :
      2*(∫ x,v (s,x)*p (s,x))+(∫ x,f (s,x)*p (s,x))≤2*amax+2*B := by
    have hpair := scalarResolventTimeField_self_pairing (Q s) (fun x => p (s,x)) (fun x => f (s,x))
      (hp.comp (measurable_const.prodMk measurable_id)) (fun x => hp0 (s,x)) (hmass s).1 (hp2 s)
      (hfi s hs) (hf2 s hs) (hden s)
    have hfm : (∫ x,f (s,x))≤amax := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hf0 s hs _)] using hfb s hs
    have hfp : Integrable (fun x => f (s,x)*p (s,x)) := (hf2 s hs).integrable_mul (hp2 s)
    have hfu : Integrable (fun x => f (s,x)*scalarResolventTransportPotential (Q s) x) :=
      (hf2 s hs).integrable_mul (scalarResolventTransportPotential_memLp_two (Q s))
    have hle : (∫ x, f (s,x)*scalarResolventTransportPotential (Q s) x) ≤ amax :=
      (integral_mono hfu (hfi s hs) (fun x => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (scalarResolventTransportPotential_bound (Q s) x)) (hf0 s hs x))).trans hfm
    have hap : 2*(∫ x,va (s,x)*p (s,x))+(∫ x,f (s,x)*p (s,x))≤amax := by
      change 2*(∫ x,scalarResolventTimeField (fun y => f (s,y)) x*p (s,x))+_≤_
      rw [hpair]
      simp_rw [mul_sub]
      rw [integral_sub hfu hfp]
      linarith only [hle]
    have hbp : (∫ x, vb (s,x)*p (s,x)) ≤ C := by
      change (∫ x, scalarResolventDriftField (fun y => g (s,y)) x * p (s,x)) ≤ C
      rw [scalarResolventDriftField_self_pairing (Q s) (fun x => p (s,x)) (fun x => g (s,x))
        (hp.comp (measurable_const.prodMk measurable_id)) (fun x => hp0 _) (hmass s).1 (hgi s hs) (hden s)]
      have hGrad (x : ℝ) : ‖scalarResolventPotentialGradient (Q s) x‖ ≤ (1 : ℝ) := by
        rw [Real.norm_eq_abs,abs_le]
        unfold scalarResolventPotentialGradient
        have hF := scalarResolventFeaturePotential_bounds (Q s) x
        have hP := scalarResolventPotential_bounds (Q s) x
        constructor <;> linarith [hF.1,hF.2,hP.1,hP.2]
      have hI := (hgi s hs).mul_bdd
        (scalarResolventPotentialGradient_memLp_two (Q s)).aestronglyMeasurable (ae_of_all _ hGrad)
      have hh := integral_mono hI.norm ((hmass s).1.const_mul C) (fun x => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hGrad x) (norm_nonneg _)).trans (by simpa using hgpoint s hs x))
      have hle := integral_mono hI hI.norm (fun x => le_abs_self _)
      exact hle.trans (by
        simpa only [integral_const_mul,(hmass s).2,mul_one] using hh)
    have hiA : Integrable (fun x => va (s,x)*p (s,x)) :=
      (scalarResolventTimeField_memLp_two _ (hfi s hs) (hf2 s hs)).integrable_mul (hp2 s)
    have hiD : Integrable (fun x => vb (s,x)*p (s,x)) :=
      (scalarResolventDriftField_L1 _ (hgi s hs)).1.mul_bdd
        (hp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (fun x => hpn (s,x)))
    simp_rw [hvsplit,add_mul]
    rw [integral_add hiA hiD]
    dsimp [C] at hbp
    linarith only [hap,hbp]
  let κ := volume.restrict (Ioc 0 T)
  let m := κ.prod (volume : Measure ℝ)
  have hcB : ∀ᵐ z ∂m, ‖c z‖ ≤ amax := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T)))] with z hz
    simpa only [Real.norm_eq_abs] using hca z.1 (Ioc_subset_Icc_self hz) z.2
  have hf₂ : MemLp f 2 m := hp2global.of_le_mul (hc.mul hp).aestronglyMeasurable (c := amax)
    (hcB.mono (fun z hz => by
      change ‖c z*p z‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
  have hfpi : Integrable (fun z => f z*p z) m := hf₂.integrable_mul hp2global
  have hvp : Integrable (fun z => v z*p z) m :=
    hvI.mul_bdd hp.aestronglyMeasurable (ae_of_all _ hpn)
  have htime : IntervalIntegrable (fun s => ∫ x,v (s,x)*p (s,x)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hvp.integral_prod_left
  have htimeFP : IntervalIntegrable (fun s => ∫ x,f (s,x)*p (s,x)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hfpi.integral_prod_left
  have hint := intervalIntegral.integral_mono_on hT.le
    ((htime.const_mul 2).add htimeFP) (intervalIntegrable_const)
    (fun s hs => hpoint s hs)
  rw [intervalIntegral.integral_add (htime.const_mul 2) htimeFP,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,← hchain] at hint
  have hE0 := (scalarResolventPairing_bounds (Q 0) (Q 0)).2
  have hET := (scalarResolventPairing_bounds (Q T) (Q T)).1
  have hEq : (fun z => f z*p z) =ᵐ[m] (fun z => F z*P z) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T)))] with z hz
    have hFlux := scalarMollifiedVariance_flux n (q z.1) (fun x => a (z.1,x))
      (ha.comp (measurable_const.prodMk measurable_id)) 0 amax le_rfl
      (fun x => (hAB z.1 (Ioc_subset_Icc_self hz) x).1) z.2
    change c z*p z = F z at hFlux
    rw [← hFlux]
  refine ⟨hfpi.congr hEq,?_⟩
  rw [← integral_congr_ae hEq,integral_prod _ hfpi,← intervalIntegral.integral_of_le hT.le]
  linarith only [hint,hE0,hET]

/-- Uniform L² occupation bound when the variance is uniformly elliptic. -/
theorem scalar_measure_mollified_with_drift_uniform_L2
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (T amin amax B : ℝ) (hT : 0<T) (hmin : 0<amin)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc amin amax ∧ |b (t,x)| ≤ B)
    (heq : HasScalarWeakEquationWithDrift q a b T)
    (n : ℕ) :
    Integrable (fun z : ℝ × ℝ => (scalarMollifiedLaw n (q z.1) z.2)^2)
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
    amin*(∫ z : ℝ × ℝ,(scalarMollifiedLaw n (q z.1) z.2)^2
      ∂((volume.restrict (Ioc 0 T)).prod volume))≤1/2+(2*amax+2*B)*T := by
  obtain ⟨hi,hbnd⟩ := scalar_measure_mollified_variance_flux_pairing_bound q hq a b ha hb T amax B hT
    (fun t ht x => ⟨⟨hmin.le.trans (hAB t ht x).1.1,(hAB t ht x).1.2⟩,(hAB t ht x).2⟩) heq n
  have hp := (scalarMollifiedLaw_spacetime_memLp_two q hq T n).integrable_sq
  refine ⟨hp,?_⟩
  rw [← integral_const_mul]
  refine (integral_mono_ae (hp.const_mul _) hi ?_).trans hbnd
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T)))] with z hz
  have hh := scalarMollifiedLawFlux_sandwich n (q z.1) (fun x => a (z.1,x))
    (ha.comp (measurable_const.prodMk measurable_id)) amin amax hmin.le
    (fun x => (hAB z.1 (Ioc_subset_Icc_self hz) x).1) z.2
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh.1 (scalarMollifiedLaw_nonnegative n (q z.1) z.2)

/-- A narrowly continuous scalar Fokker--Planck probability curve with bounded
uniformly elliptic coefficient and bounded Borel drift has a genuine Borel L1 and L2 occupation density.
The estimate holds for arbitrary initial probability laws, without moments.
The density and its sign are conclusions of the construction. -/
theorem scalar_curve_occupation_with_drift_exists_L2_density
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (T amin amax B : ℝ) (hT : 0<T) (hmin : 0<amin)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc amin amax ∧ |b (t,x)| ≤ B)
    (heq : HasScalarWeakEquationWithDrift q a b T) :
    ∃ p : ℝ × ℝ → ℝ, Measurable p ∧ (∀ z,0≤p z) ∧
      Integrable p ((volume.restrict (Ioc 0 T)).prod volume) ∧
      MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume) ∧
      scalarCurveOccupation T q hq=((volume.restrict (Ioc 0 T)).prod volume).withDensity
        (fun z => ENNReal.ofReal (p z)) ∧
      (∫ z,p z^2 ∂((volume.restrict (Ioc 0 T)).prod volume))≤(1/2+(2*amax+2*B)*T)/amin := by
  let μ := scalarCurveOccupation T q hq
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 T)).prod volume
  let f := fun n (z : ℝ × ℝ) => scalarMollifiedLaw n (q z.1) z.2
  have hf (n : ℕ) : MemLp (f n) 2 ν := scalarMollifiedLaw_spacetime_memLp_two q hq T n
  have hB (n : ℕ) : (∫ z,(f n z)^2 ∂ν)≤(1/2+(2*amax+2*B)*T)/amin := by
    apply (le_div_iff₀ hmin).mpr
    rw [mul_comm]
    exact (scalar_measure_mollified_with_drift_uniform_L2 q hq a b ha hb T amin amax B hT hmin hAB heq n).2
  obtain ⟨g,hgm,hg2,hg0,hgeq,hgb⟩ := exists_l2_density_of_uniform_l2_test_limit μ ν f hf
    ((1/2+(2*amax+2*B)*T)/amin) hB (scalar_mollified_occupation_test_tendsto T q hq)
  have hgi := l2_density_integrable_of_finite_measure μ ν g hgm hg0 hgeq
  let p := fun z => max (g z) 0
  have he : p=ᵐ[ν]g := hg0.mono (fun z hz => max_eq_left hz)
  have hpden : μ=ν.withDensity (fun z => ENNReal.ofReal (p z)) := by
    rw [hgeq]
    apply withDensity_congr_ae
    exact he.symm.mono (fun z hz => congrArg ENNReal.ofReal hz)
  refine ⟨p,hgm.max measurable_const,fun z => le_max_right _ _,hgi.congr he.symm,(memLp_congr_ae he).mpr hg2,hpden,?_⟩
  have hs : (fun z => p z^2)=ᵐ[ν](fun z => g z^2) := he.mono (fun z hz => congrArg (fun x : ℝ => x^2) hz)
  rw [integral_congr_ae hs]
  exact hgb

/-- Ellipticity implies that space-time Lebesgue null sets have zero
occupation, even when the initial law is singular. -/
theorem HasScalarWeakEquationWithDrift.occupation_absolutelyContinuous
    {q : ℝ → ProbabilityMeasure ℝ} (hq : Continuous q)
    {a b : ℝ × ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    {T amin amax B : ℝ} (hT : 0 < T) (hmin : 0 < amin)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc amin amax ∧ |b (t,x)| ≤ B)
    (heq : HasScalarWeakEquationWithDrift q a b T) :
    scalarCurveOccupation T q hq ≪ (volume.restrict (Ioc 0 T)).prod volume := by
  obtain ⟨p,_,_,_,_,hp,_⟩ :=
    scalar_curve_occupation_with_drift_exists_L2_density q hq a b ha hb T amin amax B hT hmin hAB heq
  rw [hp]
  exact withDensity_absolutelyContinuous _ _

/-- Once a curve has absolutely continuous occupation, changing the
coefficients on a space-time null set preserves its weak equation. -/
theorem HasScalarWeakEquationWithDrift.congr_of_occupation_absolutelyContinuous
    {q : ℝ → ProbabilityMeasure ℝ} (hq : Continuous q)
    {a b c d : ℝ × ℝ → ℝ} {T : ℝ}
    (hOcc : scalarCurveOccupation T q hq ≪ (volume.restrict (Ioc 0 T)).prod volume)
    (ha : a =ᵐ[(volume.restrict (Ioc 0 T)).prod volume] c)
    (hb : b =ᵐ[(volume.restrict (Ioc 0 T)).prod volume] d)
    (heq : HasScalarWeakEquationWithDrift q a b T) :
    HasScalarWeakEquationWithDrift q c d T := by
  intro f hf hk t ht
  rw [heq f hf hk t ht]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl ht.2
  have hae : ∀ᵐ z ∂scalarCurveOccupation T q hq, a z = c z ∧ b z = d z := hOcc.ae_le (ha.and hb)
  have hs' := Measure.ae_ae_of_ae_compProd
    (μ := volume.restrict (Ioc 0 T)) (κ := narrowContinuousKernel q hq)
    (p := fun z => a z = c z ∧ b z = d z) hae
  have hs : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂(q s : Measure ℝ),
      a (s,x) = c (s,x) ∧ b (s,x) = d (s,x) := hs'
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hs] with s h
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx.1,hx.2]

end
end LSV
