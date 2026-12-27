/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalConditionalMoment
import LSV.FiniteEntropyParametrization

/-! Classical calibrated currents at the spatial C² regularity of
Proposition 15.10. All moments and currents are derived from the density. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace LSV

theorem periodicXY_partialX_of_contDiff_one (F : ℝ × ℝ → ℝ) (Lx Ly : ℝ)
    (hF : ContDiff ℝ 1 F) (hp : PeriodicXY F Lx Ly) :
    PeriodicXY (partialX F) Lx Ly := by
  constructor
  · intro y
    exact derivative_periodic _ _ Lx (hp.1 y) (fun x => hasDerivAt_partialX_slice_of_contDiff_one F hF x y)
  · intro x y
    change partialX F (x,y+Ly)=partialX F (x,y)
    have he : (fun s => F (s,y+Ly)) = (fun s => F (s,y)) :=
      funext (fun s => hp.2 s y)
    rw [← (hasDerivAt_partialX_slice_of_contDiff_one F hF x (y+Ly)).deriv,
      ← (hasDerivAt_partialX_slice_of_contDiff_one F hF x y).deriv,he]

theorem periodicXY_partialY_of_contDiff_one (F : ℝ × ℝ → ℝ) (Lx Ly : ℝ)
    (hF : ContDiff ℝ 1 F) (hp : PeriodicXY F Lx Ly) :
    PeriodicXY (partialY F) Lx Ly := by
  constructor
  · intro y x
    change partialY F (x+Lx,y)=partialY F (x,y)
    have he : (fun s => F (x+Lx,s)) = (fun s => F (x,s)) :=
      funext (fun s => hp.1 s x)
    rw [← (hasDerivAt_partialY_slice_of_contDiff_one F hF (x+Lx) y).deriv,
      ← (hasDerivAt_partialY_slice_of_contDiff_one F hF x y).deriv,he]
  · intro x
    exact derivative_periodic _ _ Ly (hp.2 x) (fun y => hasDerivAt_partialY_slice_of_contDiff_one F hF x y)

namespace PeriodicLSVCoefficients

variable (d : PeriodicLSVCoefficients)

def classicalPriceVariance (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  d.a z.1*d.V z/classicalConditionalMoment d.Ly p d.V z.1

def classicalMixedKernel (z : ℝ × ℝ) : ℝ :=
  d.rho z*d.eta z.2*Real.sqrt (d.a z.1*d.V z)

def classicalPriceDensity (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  d.classicalPriceVariance p z*p z

def classicalMixedDensity (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  d.classicalMixedKernel z/Real.sqrt (classicalConditionalMoment d.Ly p d.V z.1)*p z

def classicalFactorDensity (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (d.eta z.2)^2*p z

def classicalXCurrent (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (partialX (d.classicalPriceDensity p) z+d.classicalPriceDensity p z)/2+
    partialY (d.classicalMixedDensity p) z

def classicalYCurrent (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partialY (d.classicalFactorDensity p) z/2-d.b z.2*p z

def classicalForward (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partialX (d.classicalXCurrent p) z+partialY (d.classicalYCurrent p) z

theorem classicalPriceDensity_formula (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    d.classicalPriceDensity p z =
      d.a z.1*(d.V z/classicalConditionalMoment d.Ly p d.V z.1)*p z := by
  unfold classicalPriceDensity classicalPriceVariance
  ring

theorem classicalMixedDensity_formula (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    d.classicalMixedDensity p z = d.rho z*d.eta z.2*Real.sqrt (d.classicalPriceVariance p z)*p z := by
  unfold classicalMixedDensity classicalMixedKernel classicalPriceVariance
  rw [Real.sqrt_div (mul_pos (d.pa z.1) (d.pV z)).le]
  ring

theorem classicalMixedKernel_regular :
    ContDiff ℝ 2 d.classicalMixedKernel ∧ PeriodicXY d.classicalMixedKernel d.Lx d.Ly := by
  have haV : ContDiff ℝ 2 (fun z : ℝ × ℝ => d.a z.1*d.V z) :=
    ((d.sa.of_le (by simp)).comp contDiff_fst).mul (d.sV.of_le (by simp))
  have hsqrt := haV.sqrt (fun z => (mul_pos (d.pa z.1) (d.pV z)).ne')
  have hp := ((periodic_liftX _ _ _ d.per_a).mul d.per_V).map Real.sqrt
  exact ⟨((d.srho.of_le (by simp)).mul ((d.seta.of_le (by simp)).comp contDiff_snd)).mul hsqrt,
    (d.per_rho.mul (periodic_liftY _ _ _ d.per_eta)).mul hp⟩

/-- The Brownian covariance and variance densities and the two
divergence currents have the regularity needed for integration by parts. -/
theorem classicalCurrents_regular (p : ℝ × ℝ → ℝ) (cp : ContDiff ℝ 2 p)
    (hp : ∀ z, 0 < p z) (pp : PeriodicXY p d.Lx d.Ly) :
    ContDiff ℝ 2 (d.classicalPriceDensity p) ∧ PeriodicXY (d.classicalPriceDensity p) d.Lx d.Ly ∧
    ContDiff ℝ 2 (d.classicalMixedDensity p) ∧ PeriodicXY (d.classicalMixedDensity p) d.Lx d.Ly ∧
    ContDiff ℝ 1 (d.classicalXCurrent p) ∧ PeriodicXY (d.classicalXCurrent p) d.Lx d.Ly ∧
    ContDiff ℝ 1 (d.classicalYCurrent p) ∧ PeriodicXY (d.classicalYCurrent p) d.Lx d.Ly := by
  let M := classicalConditionalMoment d.Ly p d.V
  obtain ⟨cM,perM,posM⟩ :=
    classicalConditionalMoment_regular d.Lx d.Ly d.hLy p d.V cp (d.sV.of_le (by simp)) hp d.pV pp d.per_V
  obtain ⟨cK,perK⟩ := d.classicalMixedKernel_regular
  have cA : ContDiff ℝ 2 (d.classicalPriceVariance p) :=
    (((d.sa.of_le (by simp)).comp contDiff_fst).mul (d.sV.of_le (by simp))).div
      (cM.comp contDiff_fst) (fun z => (posM z.1).ne')
  have perA : PeriodicXY (d.classicalPriceVariance p) d.Lx d.Ly :=
    ((periodic_liftX _ _ _ d.per_a).mul d.per_V).div (periodic_liftX M _ _ perM)
  have cP : ContDiff ℝ 2 (d.classicalPriceDensity p) := cA.mul cp
  have perP : PeriodicXY (d.classicalPriceDensity p) d.Lx d.Ly := perA.mul pp
  have cC : ContDiff ℝ 2 (d.classicalMixedDensity p) :=
    (cK.div ((cM.sqrt (fun x => (posM x).ne')).comp contDiff_fst)
      (fun z => (Real.sqrt_pos.mpr (posM z.1)).ne')).mul cp
  have perC : PeriodicXY (d.classicalMixedDensity p) d.Lx d.Ly :=
    (perK.div ((periodic_liftX M _ _ perM).map Real.sqrt)).mul pp
  have cH : ContDiff ℝ 2 (d.classicalFactorDensity p) :=
    (((d.seta.of_le (by simp)).comp contDiff_snd).pow 2).mul cp
  have perH : PeriodicXY (d.classicalFactorDensity p) d.Lx d.Ly :=
    ((periodic_liftY _ _ _ d.per_eta).map (fun r => r^2)).mul pp
  have perDX := periodicXY_partialX_of_contDiff_one _ _ _ (cP.of_le (by norm_num)) perP
  have perDC := periodicXY_partialY_of_contDiff_one _ _ _ (cC.of_le (by norm_num)) perC
  have perDH := periodicXY_partialY_of_contDiff_one _ _ _ (cH.of_le (by norm_num)) perH
  refine ⟨cP,perP,cC,perC,?_,?_,?_,?_⟩
  · exact (((spatialDirectionalPartial_contDiff_one (1,0) _ cP).add (cP.of_le (by norm_num))).div_const 2).add
      (spatialDirectionalPartial_contDiff_one (0,1) _ cC)
  · exact ((perDX.add perP).map (·/2)).add perDC
  · exact ((spatialDirectionalPartial_contDiff_one (0,1) _ cH).div_const 2).sub
      (((d.sb.of_le (by simp)).comp contDiff_snd).mul (cp.of_le (by norm_num)))
  · exact (perDH.map (·/2)).map₂ ((periodic_liftY _ _ _ d.per_b).mul pp) (·-·)

/-- The time-dependent equation may use either the original expression
in (15.27) or the divergence of its two currents. -/
theorem classicalForward_flux_form (p : ℝ × ℝ → ℝ) (cp : ContDiff ℝ 2 p)
    (hp : ∀ z, 0 < p z) (pp : PeriodicXY p d.Lx d.Ly) (z : ℝ × ℝ) :
    d.classicalForward p z =
      (partialX (partialX (d.classicalPriceDensity p)) z+partialX (d.classicalPriceDensity p) z)/2+
        partialX (partialY (d.classicalMixedDensity p)) z+partialY (d.classicalYCurrent p) z := by
  obtain ⟨cP,_,cC,_⟩ := d.classicalCurrents_regular p cp hp pp
  let P := d.classicalPriceDensity p
  let C := d.classicalMixedDensity p
  have cPx : ContDiff ℝ 1 (partialX P) := spatialDirectionalPartial_contDiff_one (1,0) _ cP
  have cCy : ContDiff ℝ 1 (partialY C) := spatialDirectionalPartial_contDiff_one (0,1) _ cC
  have hPx := hasDerivAt_partialX_slice_of_contDiff_one _ cPx z.1 z.2
  have hP := hasDerivAt_partialX_slice_of_contDiff_one P (cP.of_le (by norm_num)) z.1 z.2
  have hC := hasDerivAt_partialX_slice_of_contDiff_one _ cCy z.1 z.2
  have h := ((hPx.add hP).div_const 2).add hC
  have hc := (d.classicalCurrents_regular p cp hp pp).2.2.2.2.1
  have hh := hasDerivAt_partialX_slice_of_contDiff_one _ hc z.1 z.2
  have he := hh.unique h
  exact congrArg (· + partialY (d.classicalYCurrent p) z) he

end PeriodicLSVCoefficients

end LSV
