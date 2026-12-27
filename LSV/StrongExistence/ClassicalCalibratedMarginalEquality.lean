/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalCalibratedCurrents
import LSV.StrongExistence.ClassicalScalarEnergy

/-! Marginal identification for two classical calibrated densities on a
fixed periodic cylinder. The scalar equation is obtained by projection. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV

/-- A positive classical periodic probability solution of the calibrated
forward equation. Its conditional moments and scalar marginal are defined
from the density. -/
structure ClassicalCalibratedPeriodicSolution
    (d : ℝ → PeriodicLSVCoefficients) (T Lx Ly : ℝ) where
  density : ℝ × (ℝ × ℝ) → ℝ
  temporalDerivative : ℝ × (ℝ × ℝ) → ℝ
  continuous_density : ContinuousOn density (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly))
  continuous_temporalDerivative : ContinuousOn temporalDerivative (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly))
  time_derivative : ∀ t ∈ Ioo 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
    HasDerivAt (fun s => density (s,z)) (temporalDerivative (t,z)) t
  spatial_regular : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z => density (t,z))
  periodic : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => density (t,z)) Lx Ly
  positive : ∀ t ∈ Icc 0 T, ∀ z, 0 < density (t,z)
  mass : ∀ t ∈ Icc 0 T, (∫ z, density (t,z) ∂rectangleMeasure Lx Ly) = 1
  forward : ∀ t ∈ Ioo 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
    temporalDerivative (t,z) = (d t).classicalForward (fun w => density (t,w)) z

/-- A continuous density on the closed periodic cylinder has a
continuous price marginal on the closed time-price rectangle. -/
theorem continuousOn_marginal_cylinder {T Lx Ly : ℝ}
    (hT : 0 ≤ T) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : ContinuousOn F (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly))) :
    ContinuousOn (fun tx : ℝ × ℝ => marginal Ly (fun z => F (tx.1,z)) tx.2)
      (Icc 0 T ×ˢ Icc 0 Lx) := by
  let c (U v : ℝ) := max 0 (min v U)
  have hc (U : ℝ) : Continuous (c U) := continuous_const.max (continuous_id.min continuous_const)
  have hmem {U : ℝ} (hU : 0 ≤ U) (v : ℝ) : c U v ∈ Icc 0 U :=
    ⟨le_max_left _ _,max_le hU (min_le_right _ _)⟩
  have he {U v : ℝ} (hv : v ∈ Icc 0 U) : c U v = v := by
    simp [c, min_eq_left hv.2, max_eq_right hv.1]
  let e (z : (ℝ × ℝ) × ℝ) := (c T z.1.1,(c Lx z.1.2,c Ly z.2))
  have ce : Continuous e :=
    ((hc T).comp continuous_fst.fst).prodMk (((hc Lx).comp continuous_fst.snd).prodMk
      ((hc Ly).comp continuous_snd))
  have hG : Continuous (F ∘ e) := hF.comp_continuous ce
    (fun z => ⟨hmem hT z.1.1,hmem hLx z.1.2,hmem hLy z.2⟩)
  have hint := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun tx y => F (e (tx,y))) hG (isCompact_Icc (a := (0:ℝ)) (b := Ly))
  apply hint.continuousOn.congr
  intro tx htx
  change (∫ y in Icc 0 Ly, F (tx.1,(tx.2,y))) = ∫ y in Icc 0 Ly, F (e (tx,y))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  dsimp only [e]
  rw [he htx.1,he htx.2,he hy]

namespace ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}

/-- The actual price marginal of the solution. -/
def price (p : ClassicalCalibratedPeriodicSolution d T Lx Ly) (tx : ℝ × ℝ) : ℝ :=
  marginal Ly (fun z => p.density (tx.1,z)) tx.2

/-- The factor integral of the original time derivative. -/
def priceTimeDerivative (p : ClassicalCalibratedPeriodicSolution d T Lx Ly) (tx : ℝ × ℝ) : ℝ :=
  marginal Ly (fun z => p.temporalDerivative (tx.1,z)) tx.2

theorem price_hasDerivAt (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)
    {t x : ℝ} (ht : t ∈ Ioo 0 T) (hx : x ∈ Icc 0 Lx) :
    HasDerivAt (fun s => p.price (s,x)) (p.priceTimeDerivative (t,x)) t := by
  obtain ⟨l,hl₀,hlt⟩ := exists_between ht.1
  obtain ⟨r,htr,hrT⟩ := exists_between ht.2
  have hsub : Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly) ⊆ Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly) :=
    fun _ hz => ⟨⟨hl₀.le.trans hz.1.1,hz.1.2.trans hrT.le⟩,hz.2⟩
  exact classical_marginal_hasDerivAt p.density p.temporalDerivative hlt htr hx
    (p.continuous_density.mono hsub) (p.continuous_temporalDerivative.mono hsub)
    (fun s hs z hz => p.time_derivative s ⟨hl₀.trans_le hs.1,hs.2.trans_lt hrT⟩ z hz)

theorem price_forward (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)
    {t x : ℝ} (ht : t ∈ Ioo 0 T) (hx : x ∈ Icc 0 Lx)
    (hLx : (d t).Lx=Lx) (hLy : (d t).Ly=Ly) :
    p.priceTimeDerivative (t,x)=scalarForward (d t).a (fun y => p.price (t,y)) x := by
  let c := d t
  let P := fun z => p.density (t,z)
  have htc := Ioo_subset_Icc_self ht
  have cP := p.spatial_regular t htc
  have hp := p.positive t htc
  have pp : PeriodicXY P c.Lx c.Ly := by
    change PeriodicXY P (d t).Lx (d t).Ly
    rw [hLx,hLy]
    exact p.periodic t htc
  obtain ⟨_,_,cM,pM,_,_,cY,pY⟩ := c.classicalCurrents_regular P cP hp pp
  let W := fun x => c.a x*marginal Ly P x
  have cW : ContDiff ℝ 2 W := (c.sa.of_le (by simp)).mul (marginal_contDiff_two Ly P cP)
  have dW := (cW.differentiable (by norm_num) x).hasDerivAt
  have ddW := ((cW.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have hW := ((ddW.add dW).div_const 2).deriv
  have he : (∫ y in Icc 0 Ly, p.temporalDerivative (t,(x,y))) =
      marginal Ly (fun z =>
        (partialX (partialX (c.classicalPriceDensity P)) z+partialX (c.classicalPriceDensity P) z)/2+
          partialX (partialY (c.classicalMixedDensity P)) z+partialY (c.classicalYCurrent P) z) x := by
    unfold marginal
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact (p.forward t ht (x,y) ⟨hx,hy⟩).trans (c.classicalForward_flux_form P cP hp pp _)
  have hs := congrFun (classical_calibrated_generator_marginal c.Lx c.Ly c.hLy P
    c.V (c.classicalMixedDensity P) (c.classicalYCurrent P) c.a cP (c.sV.of_le (by simp))
    (c.sa.of_le (by simp)) cM cY hp c.pV pp c.per_V pM.2 pY.2) x
  have hF : c.classicalPriceDensity P =
      (fun z => c.a z.1*(c.V z/classicalConditionalMoment c.Ly P c.V z.1)*P z) :=
    funext (c.classicalPriceDensity_formula P)
  rw [← hF,hLy] at hs
  change p.priceTimeDerivative (t,x)=deriv (fun y => (deriv W y+W y)/2) x
  exact (he.trans hs).trans hW.symm

/-- All classical calibrated solutions with the same initial density
have the same price marginal, including at the endpoints. -/
theorem same_price (p₁ p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly)
    (hT : 0 < T) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx)
    (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    {a₀ B : ℝ} (ha₀ : 0 < a₀) (hB : 0 ≤ B)
    (ha : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 Lx, a₀ ≤ (d t).a x)
    (hw : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 Lx, |deriv (d t).a x+(d t).a x| ≤ B)
    (h₀ : ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, p₁.density (0,z)=p₂.density (0,z)) :
    ∀ t ∈ Icc 0 T, ∀ x, p₁.price (t,x)=p₂.price (t,x) := by
  have cp (p : ClassicalCalibratedPeriodicSolution d T Lx Ly) :
      ContinuousOn p.price (Icc 0 T ×ˢ Icc 0 Lx) :=
    continuousOn_marginal_cylinder hT.le hLx.le hLy.le _ p.continuous_density
  have cd (p : ClassicalCalibratedPeriodicSolution d T Lx Ly) :
      ContinuousOn p.priceTimeDerivative (Icc 0 T ×ˢ Icc 0 Lx) :=
    continuousOn_marginal_cylinder hT.le hLx.le hLy.le _ p.continuous_temporalDerivative
  have per (p : ClassicalCalibratedPeriodicSolution d T Lx Ly) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Function.Periodic (fun x => p.price (t,x)) Lx := by
    change Function.Periodic (marginal Ly (fun z => p.density (t,z))) Lx
    exact periodic_marginal _ _ _ (p.periodic t ht).1
  have cs (p : ClassicalCalibratedPeriodicSolution d T Lx Ly) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ContDiff ℝ 2 (fun x => p.price (t,x)) :=
    marginal_contDiff_two _ _ (p.spatial_regular t (Ioo_subset_Icc_self ht))
  have hpa (t : ℝ) (ht : t ∈ Ioo 0 T) : Function.Periodic (d t).a Lx := by
    rw [← perX t (Ioo_subset_Icc_self ht)]
    exact (d t).per_a
  have heq (p : ClassicalCalibratedPeriodicSolution d T Lx Ly) (t : ℝ) (ht : t ∈ Ioo 0 T)
      (x : ℝ) (hx : x ∈ Icc 0 Lx) :
      p.priceTimeDerivative (t,x)=scalarForward (d t).a (fun y => p.price (t,y)) x :=
    p.price_forward ht hx (perX t (Ioo_subset_Icc_self ht)) (perY t (Ioo_subset_Icc_self ht))
  apply classical_scalar_forward_unique T Lx a₀ B hT hLx ha₀ hB (fun z => (d z.1).a z.2)
    p₁.price p₂.price p₁.priceTimeDerivative p₂.priceTimeDerivative
    (cp p₁) (cp p₂) (cd p₁) (cd p₂) (fun _ ht _ hx => p₁.price_hasDerivAt ht hx)
    (fun _ ht _ hx => p₂.price_hasDerivAt ht hx) hpa (per p₁) (per p₂)
    (fun t _ => (d t).sa.of_le (by simp)) (cs p₁) (cs p₂) ha hw (heq p₁) (heq p₂)
  intro x hx
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact h₀ (x,y) ⟨hx,hy⟩

end ClassicalCalibratedPeriodicSolution
end LSV
