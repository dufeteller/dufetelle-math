/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ApproximationMarginalLower
import LSV.StrongExistence.GaussianMarginalStrips
import LSV.StrongExistence.CenteredApproximationPriceMarginal

/-! Compact-strip lower bounds for the whole family of actual periodic
price densities. The proof uses the verified convergence of that
family and the scalar score, prior to the extraction of the joint law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.OriginalLSVCoefficientValues

theorem scalarCenteredLaw_integral_of_supported_test
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (t : ℝ) (ht : t ∈ Icc 0 d.T) {R : ℝ} (hR : R ≤ driftTorusRadius n)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x ∉ Icc (-R) R, f x = 0) :
    (∫ x, f x ∂(d.scalarCenteredLaw hT n lam hlam μ₀ t ht : Measure ℝ)) =
      ∫ x in Icc (-R) R, (d.scalarClassicalDensity hT n lam hlam μ₀).jet 0
        (t,x+driftTorusRadius n)*f x := by
  let g := d.scalarClassicalDensity hT n lam hlam μ₀
  let r := driftTorusRadius n
  let k := fun x => g.jet 0 (t,x+r)*f x
  have hr : 0 < r := driftTorusRadius_pos n
  change (∫ x, f x ∂(g.centeredLaw t ht : Measure ℝ)) = _
  rw [g.centeredLaw_integral t ht _ f.continuous.stronglyMeasurable]
  have hl : (d.scalarWeakInput hT n lam hlam μ₀).L = 2*r := rfl
  rw [hl,show 2*r/2=r by ring]
  change (∫ x in Icc 0 (2*r), g.jet 0 (t,x)*f (x-r)) = ∫ x in Icc (-R) R, k x
  have hs : Icc (-R) R ⊆ Icc (-r) r := Icc_subset_Icc (neg_le_neg hR) hR
  have hk (x : ℝ) (hx : x ∉ Icc (-R) R) : k x = 0 := by
    dsimp only [k]
    rw [hf x hx,mul_zero]
  have hK : (∫ x in Icc (-r) r, k x) = ∫ x in Icc (-R) R, k x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hk x (fun hy => hx (hs hy)))).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero hk).symm
  rw [← hK]
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*r),
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  have he := intervalIntegral.integral_comp_sub_right (f := k) (a := 0) (b := 2*r) r
  rw [zero_sub,show 2*r-r=r by ring] at he
  simpa only [k,sub_add_cancel] using he

/-- For every positive-time compact strip the same lower bound holds
for all sufficiently large periodic indices. The estimate does not
require a further extraction of the original joint densities. -/
theorem scalarClassicalDensity_centered_strip_lower
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (δ R : ℝ) (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc δ d.T, ∀ x ∈ Icc (-R) R,
      c ≤ (d.scalarClassicalDensity hT n lam hlam μ₀).jet 0 (t,x+driftTorusRadius n) := by
  by_cases hδT : ¬δ ≤ d.T
  · exact ⟨1,by norm_num,Eventually.of_forall (fun _ _ ht => (hδT (ht.1.trans ht.2)).elim)⟩
  have hδT := not_not.mp hδT
  obtain ⟨P,_,_,_,_,_,_,hlim,L,rep,_,hmix,_⟩ :=
    d.scalarEuler_exists_positive_gaussian_density hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc
  let Q := scalarPathMarginal d.T hT.le P
  let q := scalarParametrixInitialMixture rep.coefficient (Q 0)
  let E := Icc δ d.T
  let p := fun n (t : E) x => (d.scalarClassicalDensity hT n lam hlam μ₀).jet 0
    (t.1,x+driftTorusRadius n)
  have he (t : E) : t.1 ∈ Ioc 0 d.T := ⟨hδ.trans_le t.2.1,t.2.2⟩
  have hbdd (t : E) : t.1 ∈ Icc 0 d.T := Ioc_subset_Icc_self (he t)
  obtain ⟨c,hc₀,hcL⟩ := (hmix.local_density_bounds hT).2 δ hδ (R+1) (by linarith)
  have hc_fin : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hcL δ ⟨le_rfl,hδT⟩ 0 (by constructor <;> linarith))
  have hlarge : ∀ᶠ n in atTop, R+1 ≤ driftTorusRadius n := by
    obtain ⟨N,hN⟩ := exists_nat_ge (R+1)
    exact (eventually_ge_atTop N).mono (fun n hn =>
      hN.trans ((Nat.cast_le.mpr hn).trans (by unfold driftTorusRadius; linarith)))
  have hpcont (n : ℕ) (t : E) : Continuous (p n t) :=
    ((d.scalarClassicalDensity hT n lam hlam μ₀).continuous 0).comp
      (continuous_const.prodMk (continuous_id.add continuous_const))
  have hqc (t : E) (x : ℝ) (hx : x ∈ Icc (-(R+1)) (R+1)) : c.toReal ≤ q (t.1,x) := by
    simpa only [ENNReal.toReal_ofReal (hmix.2.1 t.1 (he t) x).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcL t.1 t.2 x hx)
  have hqint (t : E) : IntegrableOn (fun x => q (t.1,x)) (Icc (-(R+1)) (R+1)) :=
    (hmix.2.2.1 t.1 (he t)).1.integrableOn
  have hm (e : ℝ) (he₀ : 0 < e) : ∃ r > 0, ∀ᶠ n in atTop, ∀ (t : E) x y,
      x ∈ Icc (-(R+1)) (R+1) → y ∈ Icc (-(R+1)) (R+1) → dist x y < r →
        |Real.sqrt (p n t x)-Real.sqrt (p n t y)| < e := by
    obtain ⟨s,hs,hmod⟩ := d.scalarClassicalDensity_sqrt_uniform_modulus hT K hK D DD hD hDD hb hsec δ e hδ he₀
    refine ⟨s,hs,hlarge.mono (fun n hn t x y hx hy hd => ?_)⟩
    have hcell (z : ℝ) (hz : z ∈ Icc (-(R+1)) (R+1)) :
        z+driftTorusRadius n ∈ Icc 0 (2*driftTorusRadius n) :=
      ⟨by linarith only [hz.1,hn],by linarith only [hz.2,hn]⟩
    exact hmod n lam hlam μ₀ t.1 t.2 _ (hcell x hx) _ (hcell y hy) (by simpa [Real.dist_eq] using hd)
  have hu (f : ℝ →ᵇ ℝ) (hf : ∀ x ∉ Icc (-(R+1)) (R+1), f x=0) :
      TendstoUniformly (fun n (t : E) => ∫ x in Icc (-(R+1)) (R+1), p n t x*f x)
        (fun t => ∫ x in Icc (-(R+1)) (R+1), q (t.1,x)*f x) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro e he₀
    have hu := Metric.tendstoUniformly_iff.mp (hlim f) e he₀
    filter_upwards [hu,hlarge] with n hn hnR
    intro t
    have hRight :
        (∫ x, f x ∂(Q t.1 : Measure ℝ)) = ∫ x in Icc (-(R+1)) (R+1), q (t.1,x)*f x := by
      have hqm : Measurable (fun x => q (t.1,x)) := hmix.1.comp (measurable_const.prodMk measurable_id)
      rw [← (hmix.2.2.1 t.1 (he t)).2.2.2,
        integral_withDensity_ofReal _ _ hqm.aemeasurable
          (ae_of_all _ (fun x => (hmix.2.1 t.1 (he t) x).le))]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hf x hx,mul_zero])).symm
    rw [← hRight,← d.scalarCenteredLaw_integral_of_supported_test hT n lam hlam μ₀ t.1 (hbdd t) hnR f hf]
    exact hn ⟨t.1,hbdd t⟩
  have hmin := marginal_lower_of_uniform_test_convergence p (fun t x => q (t.1,x)) hR
    (ENNReal.toReal_pos hc₀.ne' hc_fin) hpcont hqint hqc hm hu
  exact ⟨c.toReal/4,by have := ENNReal.toReal_pos hc₀.ne' hc_fin; positivity,
    hmin.mono (fun n hn t ht x hx => hn ⟨t,ht⟩ x hx)⟩

/-- Transfer a scalar lower bound to the literal marginal of the
actual selected periodic joint density in the same centered cell. -/
theorem periodicEntropyFamily_marginal_lower_of_scalar
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (n : ℕ) {δ R c : ℝ} (hδ : 0 < δ) (hR : R ≤ driftTorusRadius n)
    (hLower : ∀ t ∈ Icc δ d.T, ∀ x ∈ Icc (-R) R,
      c ≤ (d.scalarClassicalDensity hT n lam hlam μ₀).jet 0 (t,x+driftTorusRadius n)) :
    ∀ᵐ t ∂volume.restrict (Ioc δ d.T), ∀ᵐ x ∂volume.restrict (Icc (-R) R),
      c ≤ wholeSpaceFactorIntegral (d.periodicEntropyFamilyDensity hT lam hlam μ₀ n) (t,x) := by
  let F := d.periodicEntropyFamily hT lam hlam μ₀
  let g := d.classicalScalarCurve hT n lam hlam μ₀
  have hx : g.initial.Lx/2 = driftTorusRadius n := by
    change 2*driftTorusRadius n/2 = _
    ring
  have he := (F.systems n).centeredDensity_price_marginal (F.limit n)
  have he : wholeSpaceFactorIntegral (d.periodicEntropyFamilyDensity hT lam hlam μ₀ n) =ᵐ[
      (volume.restrict (Ioc 0 d.T)).prod (volume.restrict (Icc (-driftTorusRadius n) (driftTorusRadius n)))]
      (fun z => (d.scalarClassicalDensity hT n lam hlam μ₀).jet 0 (z.1,z.2+driftTorusRadius n)) := by
    have hnx : -g.initial.Lx/2 = -driftTorusRadius n := by rw [neg_div,hx]
    have hA := he
    change _ =ᵐ[(volume.restrict (Ioc 0 d.T)).prod
      (volume.restrict (Icc (-g.initial.Lx/2) (g.initial.Lx/2)))] (fun z => g.q (z.1,z.2+g.initial.Lx/2)) at hA
    rw [hnx,hx] at hA
    exact hA
  have hsub : Ioc δ d.T ⊆ Ioc (0 : ℝ) d.T := fun t ht => ⟨hδ.trans ht.1,ht.2⟩
  have hxe : Icc (-R) R ⊆ Icc (-driftTorusRadius n) (driftTorusRadius n) :=
    Icc_subset_Icc (neg_le_neg hR) hR
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset hsub (Measure.ae_ae_of_ae_prod he)] with t ht he
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset hxe he] with x hx hxeq
  rw [hxeq]
  exact hLower t (Ioc_subset_Icc_self ht) x hx

end LSV.OriginalLSVCoefficientValues
