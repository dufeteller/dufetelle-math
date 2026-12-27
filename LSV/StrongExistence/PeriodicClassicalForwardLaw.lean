/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicClassicalFrozenField
import LSV.SpatialAdjointJetExpansion
import LSV.ScalarPathBracketTime

/-! The exact classical forward equation for the frozen generator and
the comparator's probability law on a fundamental rectangle. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)

set_option maxHeartbeats 2600000 in
/-- In coordinates the frozen adjoint reproduces (15.27), including
the original mixed covariance and signed logarithmic drift. -/
theorem frozenPlanarField_adjoint {hT : 0 < T}
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hF : ∀ i, ContinuousSpatialDerivatives (p.frozenCoefficient i) (Icc 0 T))
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ × ℝ) (hx : x ∈ Icc 0 Lx ×ˢ Icc 0 Ly) :
    let G := p.frozenPlanarField (hT := hT) hF
    p.temporalDerivative (t,x) = spatialAdjointDensity
      (fun i z => G.drift i (t,z)) (fun i z => G.covariance i (t,z))
      (fun y => p.density (t,y)) x := by
  intro G
  let c := d t
  let P := fun y => p.density (t,y)
  let A := c.classicalPriceDensity P
  let C := c.classicalMixedDensity P
  let E := c.classicalFactorDensity P
  let b := fun y => c.b y.2*P y
  have ht' := Ioo_subset_Icc_self ht
  have hp := p.spatial_regular t ht'
  have pp : PeriodicXY P c.Lx c.Ly := by
    change PeriodicXY P (d t).Lx (d t).Ly
    rw [perX t ht',perY t ht']
    exact p.periodic t ht'
  have H := c.classicalCurrents_regular P hp (p.positive t ht') pp
  have hD (i : Fin 4) (y : ℝ × ℝ) : p.extendedFrozenCoefficient hT.le i (t,y) =
      p.frozenCoefficient i (t,y) := by
    unfold extendedFrozenCoefficient
    rw [scalarTimeClamp_value T hT.le t ht']
  have hb₀ : (fun y => G.drift 0 (t,y)*P y) = fun y => (-1/2 : ℝ)*A y := by
    funext y
    change -(p.extendedFrozenCoefficient hT.le 0 (t,y))/2*P y = _
    rw [hD]
    change -(c.classicalPriceVariance P y)/2*P y = (-1/2 : ℝ)*(c.classicalPriceVariance P y*P y)
    ring
  have hb₁ : (fun y => G.drift 1 (t,y)*P y) = b := by
    funext y
    exact congrArg (· * P y) (hD 3 y)
  have ha₀ : (fun y => G.covariance 0 (t,y)*P y) = A := by
    funext y
    exact congrArg (· * P y) (hD 0 y)
  have ha₁ : (fun y => G.covariance 1 (t,y)*P y) = C := by
    funext y
    exact congrArg (· * P y) (hD 1 y)
  have ha₂ : (fun y => G.covariance 2 (t,y)*P y) = E := by
    funext y
    exact congrArg (· * P y) (hD 2 y)
  have hEb : ContDiff ℝ 2 E := (((c.seta.of_le (by simp)).comp contDiff_snd).pow 2).mul hp
  have hb : ContDiff ℝ 2 b := ((c.sb.of_le (by simp)).comp contDiff_snd).mul hp
  have hY : partialY (c.classicalYCurrent P) x =
      partialY (partialY E) x/2-partialY b x := by
    let V := fun y => partialY E y
    have hV : ContDiff ℝ 1 V := spatialDirectionalPartial_contDiff_one (0,1) _ hEb
    have he : c.classicalYCurrent P = fun y => (1/2:ℝ)*V y+(-1:ℝ)*b y :=
      funext (fun z => by change V z/2-b z = _; ring)
    rw [he]
    change spatialDirectionalPartial (0,1) _ x = _
    rw [spatialDirectionalPartial_add (0,1) _ _ ((hV.differentiable (by norm_num)).const_mul _)
      ((hb.differentiable (by norm_num)).const_mul _),spatialDirectionalPartial_const_mul (0,1) _ _
      (hV.differentiable (by norm_num)),spatialDirectionalPartial_const_mul (0,1) _ _ (hb.differentiable (by norm_num))]
    change 1/2*partialY (partialY E) x + -1*partialY b x = _
    ring
  have hMix : partialX (partialY C) x = partialY (partialX C) x := by
    have hc₂ : ContDiff ℝ 2 C := H.2.2.1
    have hh := (hc₂.fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).differentiable (by norm_num) x
    change spatialDirectionalPartial (1,0) (spatialDirectionalPartial (0,1) C) x =
      spatialDirectionalPartial (0,1) (spatialDirectionalPartial (1,0) C) x
    rw [spatialDirectionalPartial_twice_eq_fderiv _ _ _ _ hh,
      spatialDirectionalPartial_twice_eq_fderiv _ _ _ _ hh]
    exact hc₂.contDiffAt.isSymmSndFDerivAt (by norm_num) (1,0) (0,1)
  rw [p.forward t ht x hx,c.classicalForward_flux_form P hp (p.positive t ht') pp,hY,hMix]
  unfold spatialAdjointDensity
  rw [hb₀,hb₁,ha₀,ha₁,ha₂]
  have hxD : partialX (fun y => (-1/2 : ℝ)*A y) x = (-1/2)*partialX A x :=
    congrFun (spatialDirectionalPartial_const_mul (1,0) _ _ (H.1.differentiable (by norm_num))) x
  rw [hxD]
  change (partialX (partialX A) x + partialX A x)/2+partialY (partialX C) x+
    (partialY (partialY E) x/2-partialY b x) = _
  ring


/-- A lift of the one-time probability to the closed fundamental
rectangle, using its original density. -/
def cellLaw (t : ℝ) (ht : t ∈ Icc 0 T) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨(rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (p.density (t,z))), by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ (fun z => (p.positive t ht z).le)),
      p.mass t ht,ENNReal.ofReal_one]
    rw [rectangleMeasure,Measure.prod_restrict]
    exact (p.spatial_regular t ht).continuous.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)⟩

theorem cellLaw_integral (t : ℝ) (ht : t ∈ Icc 0 T) (φ : ℝ × ℝ → ℝ)
    (hφ : Measurable φ) :
    (∫ z, φ z ∂(p.cellLaw t ht : Measure _)) =
      ∫ z, p.density (t,z)*φ z ∂rectangleMeasure Lx Ly := by
  change (∫ z, φ z ∂(rectangleMeasure Lx Ly).withDensity (fun y => ENNReal.ofReal (p.density (t,y)))) = _
  rw [integral_withDensity_eq_integral_toReal_smul ((p.spatial_regular t ht).continuous.measurable.ennreal_ofReal)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (p.positive t ht _).le,smul_eq_mul]

end LSV.ClassicalCalibratedPeriodicSolution
