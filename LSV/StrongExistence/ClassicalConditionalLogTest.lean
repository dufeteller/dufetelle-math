/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalCylinderRegularity

/-! The logarithm of the classical conditional density and its time
derivative. The scalar term disappears by conservation of the common
price marginal at each time. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)

/-- The classical test (log(p/q)) in the weak–strong argument. -/
def conditionalLog (w : ℝ × (ℝ × ℝ)) : ℝ :=
  Real.log (p.density w)-Real.log (p.price (w.1,w.2.1))

def conditionalLogTimeDerivative (w : ℝ × (ℝ × ℝ)) : ℝ :=
  p.temporalDerivative w/p.density w-p.priceTimeDerivative (w.1,w.2.1)/p.price (w.1,w.2.1)

theorem price_pos (hy : 0 < Ly) (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
    0 < p.price (t,x) := by
  have hc : Continuous (fun y => p.density (t,(x,y))) :=
    (p.spatial_regular t ht).continuous.comp (continuous_const.prodMk continuous_id)
  have h := positive_period_integral (fun y => p.density (t,(x,y))) Ly hy hc
    (fun y => p.positive t ht (x,y))
  simpa only [price,marginal,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hy.le] using h

theorem conditionalLog_regular (hy : 0 < Ly) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ 2 (fun z => p.conditionalLog (t,z)) ∧
      PeriodicXY (fun z => p.conditionalLog (t,z)) Lx Ly := by
  have cp := p.spatial_regular t ht
  have cq : ContDiff ℝ 2 (fun x => p.price (t,x)) := marginal_contDiff_two Ly _ cp
  have hq : Function.Periodic (fun x => p.price (t,x)) Lx := by
    change Function.Periodic (marginal Ly (fun z => p.density (t,z))) Lx
    exact periodic_marginal _ _ _ (p.periodic t ht).1
  refine ⟨(cp.log (fun z => (p.positive t ht z).ne')).sub
    ((cq.comp contDiff_fst).log (fun z => (p.price_pos hy t ht z.1).ne')),?_⟩
  constructor
  · intro y x
    dsimp only [conditionalLog]
    rw [show p.density (t,(x+Lx,y)) = p.density (t,(x,y)) from (p.periodic t ht).1 y x,
      show p.price (t,x+Lx)=p.price (t,x) from hq x]
  · intro x y
    dsimp only [conditionalLog]
    rw [show p.density (t,(x,y+Ly)) = p.density (t,(x,y)) from (p.periodic t ht).2 x y]

theorem conditionalLog_hasDerivAt (hy : 0 < Ly) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {z : ℝ × ℝ} (hz : z ∈ Icc 0 Lx ×ˢ Icc 0 Ly) :
    HasDerivAt (fun s => p.conditionalLog (s,z)) (p.conditionalLogTimeDerivative (t,z)) t :=
  ((p.time_derivative t ht z hz).log (p.positive t (Ioo_subset_Icc_self ht) z).ne').sub
    ((p.price_hasDerivAt ht hz.1).log (p.price_pos hy t (Ioo_subset_Icc_self ht) z.1).ne')

theorem continuousOn_conditionalLog (hT : 0 ≤ T) (hx : 0 ≤ Lx) (hy : 0 < Ly) :
    ContinuousOn p.conditionalLog (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
  have hq : ContinuousOn p.price (Icc 0 T ×ˢ Icc 0 Lx) :=
    continuousOn_marginal_cylinder hT hx hy.le _ p.continuous_density
  have c : Continuous (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have hq' := hq.comp c.continuousOn
    (show MapsTo (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.1))
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) (Icc 0 T ×ˢ Icc 0 Lx) from fun w hw => ⟨hw.1,hw.2.1⟩)
  exact (p.continuous_density.log (fun w hw => (p.positive w.1 hw.1 w.2).ne')).sub
    (hq'.log (fun w hw => (p.price_pos hy w.1 hw.1 w.2.1).ne'))

theorem continuousOn_conditionalLogTimeDerivative (hT : 0 ≤ T) (hx : 0 ≤ Lx) (hy : 0 < Ly) :
    ContinuousOn p.conditionalLogTimeDerivative (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
  have hq : ContinuousOn p.price (Icc 0 T ×ˢ Icc 0 Lx) :=
    continuousOn_marginal_cylinder hT hx hy.le _ p.continuous_density
  have hqD : ContinuousOn p.priceTimeDerivative (Icc 0 T ×ˢ Icc 0 Lx) :=
    continuousOn_marginal_cylinder hT hx hy.le _ p.continuous_temporalDerivative
  have c : Continuous (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have hmaps : MapsTo (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.1))
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) (Icc 0 T ×ˢ Icc 0 Lx) :=
    fun w hw => ⟨hw.1,hw.2.1⟩
  exact (p.continuous_temporalDerivative.div p.continuous_density
    (fun w hw => (p.positive w.1 hw.1 w.2).ne')).sub
    ((hqD.div hq (fun w hw => (p.price_pos hy w.1 hw.1 w.2).ne')).comp c.continuousOn hmaps)

theorem priceTimeDerivative_integral_zero {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (∫ x in Icc 0 Lx, p.priceTimeDerivative (t,x))=0 := by
  obtain ⟨l,hl₀,hlt⟩ := exists_between ht.1
  obtain ⟨r,htr,hrT⟩ := exists_between ht.2
  have hsub : Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly) ⊆ Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly) :=
    fun _ hz => ⟨⟨hl₀.le.trans hz.1.1,hz.1.2.trans hrT.le⟩,hz.2⟩
  have h := hasDerivAt_integral_rectangle_local p.density p.temporalDerivative hlt htr
    (p.continuous_density.mono hsub) (p.continuous_temporalDerivative.mono hsub)
    (fun s hs z hz => p.time_derivative s ⟨hl₀.trans_le hs.1,hs.2.trans_lt hrT⟩ z hz)
  have hh : HasDerivAt (fun _ : ℝ => (1:ℝ))
      (∫ z, p.temporalDerivative (t,z) ∂rectangleMeasure Lx Ly) t := by
    apply h.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (p.mass s hs).symm
  have hzero := hh.unique (hasDerivAt_const t (1:ℝ))
  have hi : Integrable (fun z => p.temporalDerivative (t,z)) (rectangleMeasure Lx Ly) := by
    rw [rectangleMeasure,Measure.prod_restrict]
    have hc : ContinuousOn (fun z => p.temporalDerivative (t,z)) (Icc 0 Lx ×ˢ Icc 0 Ly) :=
      p.continuous_temporalDerivative.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz => ⟨Ioo_subset_Icc_self ht,hz⟩)
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rwa [rectangleMeasure,integral_prod _ hi] at hzero

/-- The scalar part of the time derivative of the classical conditional
logarithm vanishes when paired with any integrable density having the
same price marginal. -/
theorem conditionalLog_scalar_pairing_zero (hx : 0 ≤ Lx) (hy : 0 < Ly)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (u : ℝ × ℝ → ℝ)
    (hu : Integrable u (rectangleMeasure Lx Ly))
    (hMarginal : ∀ᵐ x ∂volume.restrict (Icc 0 Lx), marginal Ly u x = p.price (t,x)) :
    (∫ z, (p.priceTimeDerivative (t,z.1)/p.price (t,z.1))*u z ∂rectangleMeasure Lx Ly)=0 := by
  let Q := fun x => p.priceTimeDerivative (t,x)/p.price (t,x)
  have hc : ContinuousOn Q (Icc 0 Lx) := by
    have cp := continuousOn_marginal_cylinder (ht.1.trans ht.2).le hx hy.le _ p.continuous_density
    have cd := continuousOn_marginal_cylinder (ht.1.trans ht.2).le hx hy.le _ p.continuous_temporalDerivative
    have h := cd.div cp (fun w hw => (p.price_pos hy w.1 hw.1 w.2).ne')
    exact h.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx' => ⟨Ioo_subset_Icc_self ht,hx'⟩)
  have hc' : ContinuousOn (fun z : ℝ × ℝ => Q z.1) (Icc 0 Lx ×ˢ Icc 0 Ly) :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => Q z.1) (rectangleMeasure Lx Ly) := by
    rw [rectangleMeasure,Measure.prod_restrict]
    exact hc'.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi := hu.bdd_mul hm (c := B)
    ((rectangleMeasure_ae_mem Lx Ly).mono (fun z hz => hB z.1 hz.1))
  change (∫ z, Q z.1*u z ∂rectangleMeasure Lx Ly)=0
  rw [rectangleMeasure,integral_prod _ hi]
  calc
    _ = ∫ x in Icc 0 Lx, p.priceTimeDerivative (t,x) := by
      apply integral_congr_ae
      filter_upwards [hMarginal,ae_restrict_mem measurableSet_Icc] with x hm hx'
      rw [integral_const_mul]
      change Q x*marginal Ly u x=p.priceTimeDerivative (t,x)
      rw [hm]
      exact div_mul_cancel₀ _ (p.price_pos hy t (Ioo_subset_Icc_self ht) x).ne'
    _ = 0 := p.priceTimeDerivative_integral_zero ht

/-- The periodic classical time derivative of the logarithmic test.
The time derivative of a classical solution on the torus is itself a
continuous periodic spatial function. -/
theorem conditionalLogTimeDerivative_regular (hy : 0 < Ly) (t : ℝ) (ht : t ∈ Icc 0 T)
    (hD : Continuous (fun z => p.temporalDerivative (t,z)))
    (hDp : PeriodicXY (fun z => p.temporalDerivative (t,z)) Lx Ly) :
    Continuous (fun z => p.conditionalLogTimeDerivative (t,z)) ∧
      PeriodicXY (fun z => p.conditionalLogTimeDerivative (t,z)) Lx Ly := by
  let Q := fun x => p.price (t,x)
  let D := fun x => p.priceTimeDerivative (t,x)
  have cq : Continuous Q := (marginal_contDiff_two Ly _ (p.spatial_regular t ht)).continuous
  have cd : Continuous D :=
    continuous_parametric_integral_of_continuous (f := fun x y => p.temporalDerivative (t,(x,y)))
      hD isCompact_Icc
  have hpq : Function.Periodic Q Lx :=
    periodic_marginal (fun z => p.density (t,z)) Lx Ly (p.periodic t ht).1
  have hpd : Function.Periodic D Lx := periodic_marginal (fun z => p.temporalDerivative (t,z)) Lx Ly hDp.1
  refine ⟨(hD.div (p.spatial_regular t ht).continuous (fun z => (p.positive t ht z).ne')).sub
    ((cd.div cq (fun x => (p.price_pos hy t ht x).ne')).comp continuous_fst),?_⟩
  constructor
  · intro y x
    change p.temporalDerivative (t,(x+Lx,y))/p.density (t,(x+Lx,y))-D (x+Lx)/Q (x+Lx) =
      p.temporalDerivative (t,(x,y))/p.density (t,(x,y))-D x/Q x
    rw [show p.temporalDerivative (t,(x+Lx,y))=p.temporalDerivative (t,(x,y)) from hDp.1 y x,
      show p.density (t,(x+Lx,y))=p.density (t,(x,y)) from (p.periodic t ht).1 y x,
      show D (x+Lx)=D x from hpd x,show Q (x+Lx)=Q x from hpq x]
  · intro x y
    change p.temporalDerivative (t,(x,y+Ly))/p.density (t,(x,y+Ly))-D x/Q x =
      p.temporalDerivative (t,(x,y))/p.density (t,(x,y))-D x/Q x
    rw [show p.temporalDerivative (t,(x,y+Ly))=p.temporalDerivative (t,(x,y)) from hDp.2 x y,
      show p.density (t,(x,y+Ly))=p.density (t,(x,y)) from (p.periodic t ht).2 x y]

end LSV.ClassicalCalibratedPeriodicSolution
