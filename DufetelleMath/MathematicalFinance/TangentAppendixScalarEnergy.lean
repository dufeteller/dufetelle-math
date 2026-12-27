/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixScalarFlux
import DufetelleMath.MathematicalFinance.TangentContinuationAnchor

/-! The unweighted time primitive and exact energy budget on the scalar price graph. -/

open Filter LSV LSV.CommonMarginal MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev H (k : ℕ) := periodicSobolevHn 1 1 k
private noncomputable abbrev X := PeriodicRectangleL2 1 1
private noncomputable abbrev μ := (cellMeasure 1).prod (cellMeasure 1)
private abbrev Cell := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
private abbrev anchor := tangentContinuationAnchorData

/-- The prescribed local variance is the only nonconstant coefficient of
the scalar price reference. -/
def tangentScalarPriceReference (d : TorusLSVData) (hx : d.Lx = 1) : TorusLSVData :=
  { tangentContinuationAnchorData with
    a := d.a
    sa := d.sa
    pa := d.pa
    per_a := by
      change Function.Periodic d.a 1
      simpa only [hx] using d.per_a }

theorem tangentScalarPriceReference_q (d : TorusLSVData) (hx : d.Lx = 1) (x : ℝ) :
    (tangentScalarPriceReference d hx).q x = 1 := by
  simp [tangentScalarPriceReference, tangentContinuationAnchorData, TorusLSVData.q, marginal]

theorem tangentScalarPriceReference_inverse_density (d : TorusLSVData) (hx : d.Lx = 1) :
    tangentInverseFibreDensity (tangentScalarPriceReference d hx) = fun _ => 1 := by
  funext z
  change (tangentScalarPriceReference d hx).q z.1 / 1 = _
  rw [tangentScalarPriceReference_q, div_one]

/-- At the scalar reference the only price current is the horizontal
derivative and the value of the variance-weighted state. -/
theorem tangentPriceCurrent_scalarReference (d : TorusLSVData) (hx : d.Lx = 1)
    (u : ℝ × ℝ → ℝ) :
    let a := fun z : ℝ × ℝ => d.a z.1
    tangentPriceCurrent (tangentScalarPriceReference d hx) u = fun z =>
      (partialX (a*u) z + (a*u) z) / 2 := by
  intro a
  let r := tangentScalarPriceReference d hx
  have mm (x : ℝ) : marginal 1 (fun _ => 1) x = 1 := by simp [marginal]
  have hw : r.aw = a := by
    funext z
    simp [r, a, tangentScalarPriceReference, tangentContinuationAnchorData, TorusLSVData.aw,
      TorusLSVData.w, TorusLSVData.M, TorusLSVData.r, TorusLSVData.q, mm]
  have hk : tangentMomentKernel r.Ly r.p r.V = fun _ => 0 := by
    funext z
    simp [r, tangentScalarPriceReference, tangentContinuationAnchorData, tangentMomentKernel,
      classicalConditionalMoment, mm]
  have hC : tangentMixedMultiplier r = fun _ => 0 := by
    funext z
    simp [r, tangentScalarPriceReference, tangentContinuationAnchorData, tangentMixedMultiplier]
  have hX : tangentDiagonalProfile r.Ly r.aw r.p (tangentMomentKernel r.Ly r.p r.V) u = a * u := by
    funext z
    simp [hw, hk, tangentDiagonalProfile, tangentMomentDirection, marginal]
  have hY : tangentCrossedProfile r.Ly (tangentMixedMultiplier r) r.p
      (tangentMomentKernel r.Ly r.p r.V) u = 0 := by
    funext z
    simp [hC, tangentCrossedProfile]
  funext z
  change (partialX _ z + _) / 2 + partialY _ z = _
  rw [hX,hY]
  simp [partialY]

theorem tangentFactorCurrent_scalarReference (d : TorusLSVData) (hx : d.Lx = 1)
    (u : ℝ × ℝ → ℝ) :
    tangentFactorCurrent (tangentScalarPriceReference d hx) u = fun z => partialY u z / 2 := by
  funext z
  simp [tangentFactorCurrent, tangentScalarPriceReference, tangentContinuationAnchorData]


private theorem partialY_lifted_marginal (u : smoothPeriodicFunctions 1 1) :
    partialY (periodicSmoothFibreAverage u).val = 0 := by
  let v := periodicSmoothFibreAverage u
  funext z
  have e := (smooth_slice_derivative_y v.val v.prop.1 z.1 z.2).deriv.symm
  change partialY v.val z = 0
  rw [e]
  change deriv (fun _ : ℝ => marginal 1 u.val z.1) z.2 = 0
  exact deriv_const _ _

set_option maxHeartbeats 2300000 in
/-- The extra factor heat term of the scalar reference vanishes on the
lifted price graph, leaving exactly the higher scalar generator. -/
theorem tangentHigherPhysicalSpatialOperator_scalarReference (s : ℕ)
    (d : TorusLSVData) (hx : d.Lx = 1) (u : periodicSobolevHn 1 1 (s+2))
    (hu : periodicHigherFibreProjection (s+2) u = u) :
    tangentHigherPhysicalSpatialOperator s (tangentScalarPriceReference d hx) rfl rfl u =
      tangentHigherScalarPriceSpatialOperator s d hx u := by
  let r := tangentScalarPriceReference d hx
  let A := tangentHigherPhysicalSpatialOperator s r (by rfl) (by rfl)
  let B := tangentHigherScalarPriceSpatialOperator s d hx
  let Q := periodicHigherFibreProjection (s+2)
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 (s+2)
  let J := smoothPeriodicHigherSobolevLinearMap 1 1 s
  have hclosed : IsClosed {v | A (Q v) = B (Q v)} :=
    isClosed_eq (A.continuous.comp Q.continuous) (B.continuous.comp Q.continuous)
  have he : A (Q u) = B (Q u) :=
    (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s+2)).induction_on u hclosed fun v => by
      let l := periodicSmoothFibreAverage v
      obtain ⟨ψ,hψ,hA⟩ := tangentHigherPhysicalSpatialOperator_on_smooth s r rfl rfl l
      obtain ⟨x,hxstate,hxgraph⟩ := tangentHigherScalarPriceCurrent_smooth_flux (s+1) d hx l
      let xₓ : smoothPeriodicFunctions 1 1 :=
        ⟨partialX x.val, smooth_partialX _ x.prop.1, periodicXY_partialX _ _ _ x.prop.1 x.prop.2⟩
      have hb : B (j l) = J (-xₓ) := by
        change -(periodicSobolevHnDx 1 1 s (tangentHigherScalarPriceCurrent (s+1) d hx (j l))) = _
        rw [hxgraph, periodicSobolevHnDx_on_smooth]
        exact (J.map_neg xₓ).symm
      have hF : tangentPriceCurrent r l.val = x.val := by
        rw [tangentPriceCurrent_scalarReference d hx l.val, hxstate]
        rfl
      have hG : tangentFactorCurrent r l.val = 0 := by
        rw [tangentFactorCurrent_scalarReference d hx l.val, partialY_lifted_marginal v]
        ext z
        simp
      have hfield : ψ = -xₓ := by
        apply Subtype.ext
        funext z
        change ψ.val z = -(partialX x.val z)
        rw [hψ, hF, hG]
        simp [partialY]
      change A (Q (j v)) = B (Q (j v))
      rw [show Q (j v) = j l from periodicHigherFibreProjection_on_smooth _ _,
        show A (j l) = J ψ from hA, hb, hfield]
  exact (show Q u = u from hu) ▸ he

private theorem tangentAppendixAnchor_primitiveContinuity :
    TangentPrimitiveContinuity (fun _ : ℝ => anchor) := by
  have h (c : ℝ) : TangentSpatialJetContinuity (fun (_ : ℝ) (_ : ℝ × ℝ) => c) :=
    ⟨fun _ => contDiff_const, continuous_const,
      by simpa [partialX] using (continuous_const : Continuous (fun _ : ℝ × (ℝ × ℝ) => (0 : ℝ))),
      by simpa [partialY] using (continuous_const : Continuous (fun _ : ℝ × (ℝ × ℝ) => (0 : ℝ)))⟩
  exact ⟨h 1, h 1, h 0, h 1, h 1, continuous_const⟩

private theorem tangentAppendixAnchor_inverseFibreDensity :
    tangentInverseFibreDensity anchor = fun _ => 1 := by
  funext z
  simp [tangentInverseFibreDensity, anchor, tangentContinuationAnchorData, TorusLSVData.q, marginal]

/-- At the homogeneous reference the weighted quadratic form is
the squared unweighted state norm on the entire spatial graph. -/
theorem tangentAppendixClosedEnergy_anchor_eq_sq (k : ℕ) (u : H k) :
    tangentAppendixClosedEnergy k (tangentAppendixClosedWeight anchor) u =
      tangentAppendixClosedStateNorm k u ^ 2 := by
  rw [tangentAppendixClosedStateNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  unfold tangentAppendixClosedEnergy
  refine Finset.sum_congr rfl fun α _ => ?_
  have h : Analysis.lpBoundedMultiplier (tangentAppendixClosedWeight anchor) (u.val α) = u.val α := by
    apply Lp.ext
    have ha := tangentAppendixClosedWeight_ae anchor
    rw [tangentAppendixAnchor_inverseFibreDensity] at ha
    filter_upwards [ha, Analysis.lpBoundedMultiplier_coe (tangentAppendixClosedWeight anchor) (u.val α)]
      with z hw hu
    rw [hu, hw, one_mul]
  rw [h, real_inner_self_eq_norm_sq]

private theorem tangentAppendixClosedEnergy_zeroWeight (k : ℕ) (u : H k) :
    tangentAppendixClosedEnergy k 0 u = 0 := by
  unfold tangentAppendixClosedEnergy
  refine Finset.sum_eq_zero fun α _ => ?_
  have h : Analysis.lpBoundedMultiplier (0 : BoundedContinuousFunction (ℝ × ℝ) ℝ) (u.val α) = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero (μ := μ) (E := ℝ) (p := 2),
      Analysis.lpBoundedMultiplier_coe (0 : BoundedContinuousFunction (ℝ × ℝ) ℝ) (u.val α)] with z hz h
    rw [h, hz]
    exact zero_mul _
  rw [h, inner_zero_right]

set_option maxHeartbeats 2100000 in
/-- The unweighted state energy of a closed zero-trace time graph is
the primitive of twice the tested weak derivative. -/
theorem tangentAppendixClosedUnweightedEnergy_eq_integral_on_graph {T : ℝ} (hT : 0 ≤ T)
    (s : ℕ) (u : periodicHigherEnergyGraph 1 1 T s) :
    let tr := fun t => periodicHigherContinuousTrace hT s u (Analysis.clampTimeInterval hT t)
    let e := fun t => 2 * tangentAppendixClosedSourceTest anchor s (u.val.1 t) (u.val.2 t)
    IntervalIntegrable e volume 0 T ∧
      ∀ t ∈ Icc 0 T, tangentAppendixClosedStateNorm (s+1) (tr t) ^ 2 = ∫ r in 0..t, e r := by
  intro tr e
  have hw : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun _ : ℝ => tangentAppendixClosedWeight anchor) 0 t :=
    fun t _ => hasDerivAt_const t _
  have h := tangentAppendixClosedEnergy_eq_integral_on_graph hT s (fun _ => anchor)
    (fun _ => rfl) (fun _ => rfl) tangentAppendixAnchor_primitiveContinuity (fun _ => 0) continuous_const
    hw 0 (fun _ _ => by rw [norm_zero]) u
  simpa only [tangentAppendixClosedEnergy_anchor_eq_sq, tangentAppendixClosedEnergy_zeroWeight, add_zero]
    using And.intro h.1 h.2.2

private theorem tangentAppendixClosedWeight_mul_of_inverse_one (d : TorusLSVData)
    (h : tangentInverseFibreDensity d = fun _ => 1) (u : X) :
    Analysis.lpBoundedMultiplier (tangentAppendixClosedWeight d) u = u := by
  apply Lp.ext
  have hw := tangentAppendixClosedWeight_ae d
  rw [h] at hw
  filter_upwards [hw, Analysis.lpBoundedMultiplier_coe (tangentAppendixClosedWeight d) u] with z hz he
  rw [he, hz, one_mul]

private theorem tangentAppendixClosedWeightedDerivative_of_inverse_one (d : TorusLSVData)
    (h : tangentInverseFibreDensity d = fun _ => 1) (i : Fin 2) (u g : X) :
    Analysis.lpBoundedMultiplier (tangentAppendixClosedWeightDerivative d i) u +
      Analysis.lpBoundedMultiplier (tangentAppendixClosedWeight d) g = g := by
  apply Lp.ext
  have hD := tangentAppendixClosedWeightedDerivative_ae d i u g u g (Filter.EventuallyEq.rfl) (Filter.EventuallyEq.rfl)
  rw [h] at hD
  refine hD.trans (ae_of_all _ fun z => ?_)
  simp [partialX,partialY]

private theorem tangentAppendixClosedSourceTest_eq_of_inverse_one (d d' : TorusLSVData)
    (h : tangentInverseFibreDensity d = fun _ => 1) (h' : tangentInverseFibreDensity d' = fun _ => 1)
    (s : ℕ) (u : H (s+2)) (f : H s) :
    tangentAppendixClosedSourceTest d s u f = tangentAppendixClosedSourceTest d' s u f := by
  unfold tangentAppendixClosedSourceTest
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs
  · rw [tangentAppendixClosedWeight_mul_of_inverse_one d h,
      tangentAppendixClosedWeight_mul_of_inverse_one d' h']
  · rw [tangentAppendixClosedWeightedDerivative_of_inverse_one d h,
      tangentAppendixClosedWeightedDerivative_of_inverse_one d' h']
  · rw [tangentAppendixClosedWeightedDerivative_of_inverse_one d h,
      tangentAppendixClosedWeightedDerivative_of_inverse_one d' h']

set_option maxHeartbeats 2300000 in
/-- The synthetic reference has the scalar price current on every
closed Sobolev state. -/
theorem tangentHigherScalarPriceCurrent_eq_reference (s : ℕ)
    (d : TorusLSVData) (hx : d.Lx = 1) (u : H (s+2)) :
    let r := tangentScalarPriceReference d hx
    (tangentHigherCurrentsFromMultipliers s (tangentHigherPhysicalMultipliers (s+2) r rfl rfl) u).1 =
      tangentHigherScalarPriceCurrent (s+1) d hx u := by
  intro r
  let M := tangentHigherPhysicalMultipliers (s+2) r (by rfl) (by rfl)
  let F := tangentHigherCurrentsFromMultipliers s M
  let B := tangentHigherScalarPriceCurrent (s+1) d hx
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 (s+1)
  have he : (fun v => (F v).1) = fun v => B v := by
    apply (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s+2)).equalizer F.continuous.fst B.continuous
    funext w
    obtain ⟨x,y,hX,_,hF⟩ := tangentHigherCurrentsFromMultipliers_physical_on_smooth s r rfl rfl M
      (fun i f => periodicUnitSobolevMultiplier_on_smooth (s+2) (tangentHigherSmoothCoefficients r rfl rfl i) f) w
    obtain ⟨v,hv,hB⟩ := tangentHigherScalarPriceCurrent_smooth_flux (s+1) d hx w
    have e : x = v := by
      apply Subtype.ext
      rw [hX,show tangentPriceCurrent r w.val = _ from tangentPriceCurrent_scalarReference d hx w.val,hv]
      rfl
    change (F (smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) w)).1 = B _
    exact (congrArg Prod.fst hF).trans ((congrArg j e).trans hB.symm)
  exact congrFun he u

set_option maxHeartbeats 2100000 in
/-- On the lifted price graph the mixed source test of the scalar
negative divergence is the unweighted scalar current test. -/
theorem tangentAppendixClosedSourceTest_scalarSpatialOperator (s : ℕ)
    (d : TorusLSVData) (hx : d.Lx = 1) (u : H (s+2))
    (hu : periodicHigherFibreProjection (s+2) u = u) :
    tangentAppendixClosedSourceTest tangentContinuationAnchorData s u
      (tangentHigherScalarPriceSpatialOperator s d hx u) =
      tangentAppendixClosedScalarFluxTest d hx (s+1) u := by
  let r := tangentScalarPriceReference d hx
  let K := tangentHigherScalarPriceSpatialOperator s d hx
  let M := tangentHigherPhysicalMultipliers (s+2) r (by rfl) (by rfl)
  let F := tangentHigherCurrentsFromMultipliers s M u
  let Dy := periodicSobolevHnDy 1 1 (s+1)
  have hw := tangentScalarPriceReference_inverse_density d hx
  have hwa := tangentAppendixAnchor_inverseFibreDensity
  have hSource := tangentAppendixClosedSourceTest_eq_of_inverse_one tangentContinuationAnchorData r hwa hw s u (K u)
  have hF := tangentAppendixClosedSourceTest_physicalSpatialOperator r rfl rfl s u
  have hA := tangentHigherPhysicalSpatialOperator_scalarReference s d hx u hu
  have hdy : Dy u = 0 := by
    have e : Dy (periodicHigherFibreProjection (s+2) u) = 0 :=
      DFunLike.congr_fun (periodicHigherFibreProjection_dy_eq_zero (s+1)) u
    rwa [hu] at e
  have hpx : F.1 = tangentHigherScalarPriceCurrent (s+1) d hx u :=
    tangentHigherScalarPriceCurrent_eq_reference s d hx u
  have full : tangentAppendixClosedFullFluxTest r s M u = tangentAppendixClosedScalarFluxTest d hx (s+1) u := by
    unfold tangentAppendixClosedFullFluxTest tangentAppendixClosedScalarFluxTest
    refine Finset.sum_congr rfl fun α _ => ?_
    let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
    let Dx := periodicSobolevHnDx 1 1 (s+1)
    have hdyα : (Dy u).val α = (0 : X) := congrArg (fun v : H (s+1) => v.val α) hdy
    have hpxα := congrArg (fun v : H (s+1) => v.val α) hpx
    change ⟪Analysis.lpBoundedMultiplier (tangentAppendixClosedWeightDerivative r 0) ((R u).val α) +
        Analysis.lpBoundedMultiplier (tangentAppendixClosedWeight r) ((Dx u).val α), F.1.val α⟫_ℝ +
      ⟪Analysis.lpBoundedMultiplier (tangentAppendixClosedWeightDerivative r 1) ((R u).val α) +
        Analysis.lpBoundedMultiplier (tangentAppendixClosedWeight r) ((Dy u).val α), F.2.val α⟫_ℝ = _
    rw [tangentAppendixClosedWeightedDerivative_of_inverse_one r hw,
      tangentAppendixClosedWeightedDerivative_of_inverse_one r hw,
      hdyα, hpxα, inner_zero_left, add_zero]
    exact real_inner_comm _ _
  have hs : tangentAppendixClosedSourceTest r s u (K u) = tangentAppendixClosedFullFluxTest r s M u :=
    (congrArg (tangentAppendixClosedSourceTest r s u) hA.symm).trans hF
  exact hSource.trans (hs.trans full)

set_option maxHeartbeats 2300000 in
/-- The order-`s` scalar time derivative, tested against the unweighted
state, satisfies the Appendix A rate budget with coefficient `a₀/2`. -/
theorem tangentAppendixClosedScalarRate_le (s : ℕ) (d : TorusLSVData) (hx : d.Lx = 1)
    (u : H (s+2)) (hfixed : periodicHigherFibreProjection (s+2) u = u)
    (f v : H s) (hfv : f = tangentHigherScalarPriceSpatialOperator s d hx u + v)
    (a₀ : ℝ) (ha : ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ d.a x)
    (B₀ B₁ : ℕ → ℕ → ℝ)
    (hB₀ : ∀ i j, i+j ≤ s+1 → ∀ z ∈ Cell,
      |mixedPartial (i,j) (tangentScalarPriceSmoothCoefficients d).1 z| ≤ B₀ i j)
    (hB₁ : ∀ i j, i+j ≤ s+1 → ∀ z ∈ Cell,
      |mixedPartial (i,j) (tangentScalarPriceSmoothCoefficients d).2 z| ≤ B₁ i j)
    (hR : 0 ≤ tangentScalarPriceRemainderBudget (s+1) B₀ B₁) :
    let k := s+1
    let A := tangentAppendixClosedStateNorm k (periodicSobolevHnRestrict 1 1 (Nat.le_succ k) u)
    let D := tangentAppendixClosedGradientNorm k u
    let K := tangentScalarPriceRemainderBudget k B₀ B₁ + 2 * tangentAppendixSourceFactor k
    tangentAppendixClosedSourceTest tangentContinuationAnchorData s u v + a₀/2 * D^2 ≤
      K * (A^2 + A * D + (A+D)*‖f‖) := by
  intro k A D K
  let c := tangentAppendixSourceFactor k
  let R := tangentScalarPriceRemainderBudget k B₀ B₁
  let g := a₀/2
  let anchor := tangentContinuationAnchorData
  let S := tangentAppendixClosedSourceTest anchor s u
  let Flux := tangentAppendixClosedScalarFluxTest d hx k u
  let Principal := tangentAppendixClosedScalarPrincipalTest d k u
  have hw := tangentAppendixAnchor_inverseFibreDensity
  have hS : |S f| ≤ 2 * c * ‖f‖ * (A+D) := by
    have i₁ : ∀ᵐ z ∂rectangleMeasure 1 1, |tangentInverseFibreDensity anchor z| ≤ 1 := by
      rw [hw]
      exact ae_of_all _ fun _ => by norm_num
    have ix : ∀ᵐ z ∂rectangleMeasure 1 1, |partialX (tangentInverseFibreDensity anchor) z| ≤ 1 := by
      rw [hw]
      exact ae_of_all _ fun _ => by simp [partialX]
    have iy : ∀ᵐ z ∂rectangleMeasure 1 1, |partialY (tangentInverseFibreDensity anchor) z| ≤ 1 := by
      rw [hw]
      exact ae_of_all _ fun _ => by simp [partialY]
    have e := abs_tangentAppendixClosedSourceTest_le anchor rfl rfl s u f 1 zero_le_one i₁ ix iy
    simpa only [mul_one] using e
  have hFlux : |Flux - Principal| ≤ R * A * D :=
    abs_tangentAppendixClosedScalarFluxTest_sub_principal_le d hx k B₀ B₁ hB₀ hB₁ u
  have hPrinc : g * D^2 ≤ Principal :=
    tangentAppendixClosedScalarPrincipal_coercivity d k u hfixed a₀ ha
  have hEq : S f = Flux + S v := by
    have he := tangentAppendixClosedSourceTest_add anchor s u (tangentHigherScalarPriceSpatialOperator s d hx u) v
    have op := tangentAppendixClosedSourceTest_scalarSpatialOperator s d hx u hfixed
    change S (_ + v) = S _ + S v at he
    change S _ = Flux at op
    rw [hfv, he, op]
  have hF := (le_abs_self (S f)).trans hS
  have hP := (neg_abs_le (Flux - Principal)).trans' (neg_le_neg hFlux)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hK : 0 ≤ K := add_nonneg hR (mul_nonneg (by norm_num) hc)
  have rK : R ≤ K := by change R ≤ R + 2*c; linarith only [hc]
  have cK : 2*c ≤ K := by change 2*c ≤ R + 2*c; linarith only [hR]
  calc
    S v + g*D^2 ≤ R * (A*D) + (2*c) * ((A+D)*‖f‖) := by
      linarith only [hEq, hPrinc, hP, hF]
    _ ≤ K * (A*D) + K * ((A+D)*‖f‖) := add_le_add
      (mul_le_mul_of_nonneg_right rK (mul_nonneg hA hD))
      (mul_le_mul_of_nonneg_right cK (mul_nonneg (add_nonneg hA hD) (norm_nonneg _)))
    _ ≤ _ := by
      have h := mul_nonneg hK (sq_nonneg A)
      linarith only [h]

end DufetelleMath.MathematicalFinance
