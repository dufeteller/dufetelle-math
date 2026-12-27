/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicScalarFluxPrimitive
import LSV.StrongExistence.WeakRelativeScalarPrice
import LSV.ScalarCompactTestTimeControl

/-! Classical scalar solutions satisfy the weak equation with the
original initial price density. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV

/-- Pair the classical scalar forward operator with a smooth periodic
test by integrating twice on the price circle. -/
theorem scalarForward_test_pair {L : ℝ} (hL : 0 ≤ L)
    (a q ψ : ℝ → ℝ) (ha : ContDiff ℝ 2 a) (hq : ContDiff ℝ 2 q) (hψ : ContDiff ℝ ∞ ψ)
    (pa : Function.Periodic a L) (pq : Function.Periodic q L)
    (pψ : Function.Periodic ψ L) :
    (∫ x in Icc 0 L, scalarForward a q x*ψ x)=
      (∫ x in Icc 0 L, (a x*q x)*(deriv (deriv ψ) x-deriv ψ x))/2 := by
  let P := fun x => a x*q x
  have hP : ContDiff ℝ 2 P := ha.mul hq
  have pP : Function.Periodic P L := pa.mul pq
  have dP (x : ℝ) : HasDerivAt P (deriv P x) x :=
    (hP.differentiable (by norm_num) x).hasDerivAt
  have hP' : ContDiff ℝ 1 (deriv P) := hP.deriv' (n := 1)
  have ddP (x : ℝ) : HasDerivAt (deriv P) (deriv (deriv P) x) x :=
    (hP'.differentiable one_ne_zero x).hasDerivAt
  have hψ' := (contDiff_infty_iff_deriv.mp hψ).2
  have dψ (x : ℝ) := (hψ.differentiable (by simp) x).hasDerivAt
  have ddψ (x : ℝ) := (hψ'.differentiable (by simp) x).hasDerivAt
  have h₁ := periodic_ibp_Icc P (deriv P) ψ (deriv ψ) L hL pP pψ dP dψ hP'.continuous hψ'.continuous
  have h₂ := periodic_ibp_Icc (deriv P) (deriv (deriv P)) ψ (deriv ψ) L hL
    (scalar_periodic_deriv pP) pψ ddP dψ (hP'.continuous_deriv (by simp)) hψ'.continuous
  have h₃ := periodic_ibp_Icc P (deriv P) (deriv ψ) (deriv (deriv ψ)) L hL pP
    (scalar_periodic_deriv pψ) dP ddψ hP'.continuous (hψ'.continuous_deriv (by simp))
  have hi₁ : IntegrableOn (fun x => deriv (deriv P) x*ψ x) (Icc 0 L) volume :=
    ((hP'.continuous_deriv (by simp)).mul hψ.continuous).integrableOn_Icc
  have hi₂ : IntegrableOn (fun x => deriv P x*ψ x) (Icc 0 L) volume :=
    (hP'.continuous.mul hψ.continuous).integrableOn_Icc
  have hi₃ : IntegrableOn (fun x => P x*deriv (deriv ψ) x) (Icc 0 L) volume :=
    (hP.continuous.mul (hψ'.continuous_deriv (by simp))).integrableOn_Icc
  have hi₄ : IntegrableOn (fun x => P x*deriv ψ x) (Icc 0 L) volume :=
    (hP.continuous.mul hψ'.continuous).integrableOn_Icc
  have e₁ : (∫ x in Icc 0 L, scalarForward a q x*ψ x)=
      ((∫ x in Icc 0 L, deriv (deriv P) x*ψ x)+(∫ x in Icc 0 L, deriv P x*ψ x))/2 := by
    rw [← integral_add hi₁ hi₂,← integral_div]
    apply integral_congr_ae
    refine ae_of_all _ (fun x => ?_)
    have hx : scalarForward a q x=(deriv (deriv P) x+deriv P x)/2 :=
      (((ddP x).add (dP x)).div_const 2).deriv
    dsimp only
    rw [hx]
    ring
  have e₂ : (∫ x in Icc 0 L, (a x*q x)*(deriv (deriv ψ) x-deriv ψ x)) =
      (∫ x in Icc 0 L, P x*deriv (deriv ψ) x)-(∫ x in Icc 0 L, P x*deriv ψ x) := by
    rw [← integral_sub hi₃ hi₄]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by dsimp [P]; ring)
  rw [e₁,e₂]
  linarith

namespace ClassicalScalarPriceCurve

variable {d : ℝ → PeriodicLSVCoefficients} {T L : ℝ}
  (Q : ClassicalScalarPriceCurve d T L)

/-- The classical scalar curve has the weak equation with its initial
trace for the very same variance coefficient. -/
theorem tests_with_initial (hT : 0 < T) (hL : 0 < L)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=L) :
    TestsScalarFluxWithInitial T L Q.density (fun w => (d w.1).a w.2*Q.density w)
      (fun x => Q.density (0,x)) := by
  intro ψ hψ hper β hs
  let m := fun t => ∫ x in Icc 0 L, Q.density (t,x)*ψ x
  let p := fun t => ∫ x in Icc 0 L, Q.temporalDerivative (t,x)*ψ x
  let b := fun t => deriv (β : ℝ → ℝ) t*m t+β t*p t
  have hψc : Continuous (fun w : ℝ × ℝ => ψ w.2) := hψ.continuous.comp continuous_snd
  have cM := Q.continuous_density.mul hψc.continuousOn
  have cP := Q.continuous_temporalDerivative.mul hψc.continuousOn
  have cm : ContinuousOn m (Icc 0 T) := continuousOn_integral_price_interval T L hT.le hL.le _ cM
  have cp : ContinuousOn p (Icc 0 T) := continuousOn_integral_price_interval T L hT.le hL.le _ cP
  have cb : ContinuousOn b (Icc 0 T) :=
    ((β.property.1.continuous_deriv (by simp)).continuousOn.mul cm).add
      (β.property.1.continuous.continuousOn.mul cp)
  have dM (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt m (p t) t := by
    obtain ⟨l,hl₀,hlt⟩ := exists_between ht.1
    obtain ⟨r,htr,hrT⟩ := exists_between ht.2
    have hsub : Icc l r ×ˢ Icc 0 L ⊆ Icc 0 T ×ˢ Icc 0 L :=
      fun z hz => ⟨⟨hl₀.le.trans hz.1.1,hz.1.2.trans hrT.le⟩,hz.2⟩
    exact hasDerivAt_integral_compact_local volume isCompact_Icc measurableSet_Icc
      _ _ hlt htr (cM.mono hsub) (cP.mono hsub)
      (fun s ht x hx => (Q.time_derivative s ⟨hl₀.trans_le ht.1,ht.2.trans_lt hrT⟩ x hx).mul_const (ψ x))
  have db (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (fun s => β s*m s) (b t) t :=
    ((β.property.1.differentiable (by simp) t).hasDerivAt.mul (dM t ht))
  have iB : IntervalIntegrable b volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 (cb.integrableOn_compact isCompact_Icc)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (β.property.1.continuous.continuousOn.mul cm) db iB
  have hβ : β T=0 :=
    Function.notMem_support.mp (fun h => (lt_irrefl T) (hs (subset_tsupport _ h)))
  change (∫ y in 0..T, b y)=β T*m T-β 0*m 0 at h
  rw [hβ,zero_mul,zero_sub,intervalIntegral.integral_of_le hT.le] at h
  have i₁ : Integrable (fun t => deriv (β : ℝ → ℝ) t*m t) (activeTimeMeasure T) :=
    (((β.property.1.continuous_deriv (by simp)).continuousOn.mul cm).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have i₂ : Integrable (fun t => β t*p t) (activeTimeMeasure T) :=
    ((β.property.1.continuous.continuousOn.mul cp).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  change (∫ t, deriv (β : ℝ → ℝ) t*m t+β t*p t ∂activeTimeMeasure T) = _ at h
  rw [integral_add i₁ i₂] at h
  have he : (∫ t, β t*p t ∂activeTimeMeasure T)=
      ∫ t, β t*(∫ x in Icc 0 L, ((d t).a x*Q.density (t,x))*(deriv (deriv ψ) x-deriv ψ x))/2
        ∂activeTimeMeasure T := by
    apply integral_congr_ae
    have ht : ∀ᵐ t ∂activeTimeMeasure T, t∈Ioo 0 T := by
      change ∀ᵐ t ∂volume.restrict (Ioc 0 T), t∈Ioo 0 T
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [ht] with t ht
    have hp : Function.Periodic (d t).a L := by
      rw [← perX t (Ioo_subset_Icc_self ht)]
      exact (d t).per_a
    have hc := scalarForward_test_pair hL.le (d t).a (fun x => Q.density (t,x)) ψ
      ((d t).sa.of_le (by simp)) (Q.spatial_regular t ht) hψ hp
      (Q.periodic t (Ioo_subset_Icc_self ht)) hper
    have hh : p t=∫ x in Icc 0 L, scalarForward (d t).a (fun x => Q.density (t,x)) x*ψ x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Q.forward t ht x hx]
    change β t*p t = _
    rw [hh,hc]
    ring
  rw [he] at h
  change (∫ t, deriv (β : ℝ → ℝ) t*m t ∂activeTimeMeasure T) + _ + β 0*m 0=0
  linarith only [h]

end ClassicalScalarPriceCurve

/-- The factor average of a positive classical joint solution is a
classical scalar price curve. -/
def ClassicalCalibratedPeriodicSolution.toScalarPriceCurve
    {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
    (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly) :
    ClassicalScalarPriceCurve d T Lx where
  density := p.price
  temporalDerivative := p.priceTimeDerivative
  continuous_density := continuousOn_marginal_cylinder hT.le hx.le hy.le _ p.continuous_density
  continuous_temporalDerivative := continuousOn_marginal_cylinder hT.le hx.le hy.le _ p.continuous_temporalDerivative
  time_derivative _ ht _ hcell := p.price_hasDerivAt ht hcell
  spatial_regular t ht := marginal_contDiff_two Ly _ (p.spatial_regular t (Ioo_subset_Icc_self ht))
  periodic t ht := periodic_marginal (fun z => p.density (t,z)) Lx Ly (p.periodic t ht).1
  forward t ht _ hc := p.price_forward ht hc (perX t (Ioo_subset_Icc_self ht)) (perY t (Ioo_subset_Icc_self ht))

end LSV
