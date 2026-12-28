/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRClosedTransportEnergy

/-! Quantitative principal and lower-order flux estimates at the stationary CIR pivot. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- The original gamma projection costs at most the factor profile norm
times the norm of the corresponding physical jet coordinate. -/
theorem cirClosedEnergyFactorMoment_norm_le {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 (gammaMeasure ν rate)) (i : Fin 3)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    ‖cirClosedEnergyFactorMoment hν hr j heavy hψ i u‖ ≤
      Real.sqrt (∫ y, (ψ y)^2 ∂gammaMeasure ν rate) *
        ‖cirClosedEnergyGraph_component ν rate _ i u‖ := by
  let μ := cirEnergyMeasure ν rate j heavy
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : w.prod γ ≤ (1 : ℝ≥0∞) • μ := by
    simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  let A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (w.prod γ) := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ
  let P := productL2FactorPairing w hψ
  let s := cirClosedEnergyGraph_component ν rate μ i u
  have hA : ‖A‖ ≤ 1 := by
    simpa only [A, ENNReal.toReal_one, Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) ENNReal.one_ne_top hμ)
  have hP := norm_productL2FactorPairing_le w hψ
  change ‖P (A s)‖ ≤ _
  calc
    _ ≤ ‖P‖ * ‖A s‖ := P.le_opNorm _
    _ ≤ Real.sqrt (∫ y, (ψ y)^2 ∂γ) * (1*‖s‖) :=
      mul_le_mul hP ((A.le_opNorm s).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
        (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [one_mul]

/-- The normalized moment costs the square root of its exact second moment,
while its price derivative costs at most the horizontal energy norm. -/
theorem cirClosedEnergyNormalizedMoments_norm_le {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    ‖cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0 u‖ ≤
      Real.sqrt (1+1/ν)*‖cirClosedEnergyGraph_component ν rate _ 0 u‖ ∧
    ‖cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1 u‖ ≤
      ‖cirClosedEnergyGraph_component ν rate _ 1 u‖ := by
  obtain ⟨h₁,h₂,-⟩ := DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr
  refine ⟨(cirClosedEnergyFactorMoment_norm_le hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0 u).trans_eq ?_,
    (cirClosedEnergyFactorMoment_norm_le hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1 u).trans_eq ?_⟩
  · exact congrArg (fun t : ℝ => Real.sqrt t * _) h₂
  · have hm : (∫ y, (Real.sqrt (rate*y/ν))^2 ∂gammaMeasure ν rate) = 1 :=
      (integral_congr_ae ((ae_nonneg_gammaMeasure ν rate).mono fun y hy =>
        Real.sq_sqrt (div_nonneg (mul_nonneg hr.le hy) (by linarith)))).trans h₁
    simp only [hm, Real.sqrt_one, one_mul]

/-- In the light stationary pivot, lifting by the direct root costs one
and lifting by its inverse costs the square root of the inverse moment. -/
theorem cirRankOneFactorLift_light_norm_le {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (inverse : Bool)
    (u : Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j))) :
    ‖cirRankOneFactorLift hν hr j false inverse u‖ ≤
      (if inverse then Real.sqrt (ν/(ν-1)) else 1)*‖u‖ := by
  let μ := cirEnergyMeasure ν rate j false
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let g := cirRankOneFactorLift hν hr j false inverse u
  let q (y : ℝ) := if inverse then (Real.sqrt (rate*y/ν))⁻¹ else Real.sqrt (rate*y/ν)
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : μ = w.prod γ := cirLightEnergyMeasure_eq_prod ν rate j
  change ‖g‖ ≤ _
  apply le_of_sq_le_sq _ (by cases inverse <;> positivity)
  rw [mul_pow, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have he : (∫ z, ⟪g z, g z⟫_ℝ ∂μ) = (∫ x, (u x)^2 ∂w)*(∫ y, (q y)^2 ∂γ) := by
    have hh : (∫ z, ⟪g z, g z⟫_ℝ ∂μ) = ∫ z, (u z.1)^2*(q z.2)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [cirRankOneFactorLift_ae hν hr j false inverse u] with z hz
      change g z = u z.1*q z.2 at hz
      rw [hz, Real.inner_apply, ← sq, mul_pow]
    rw [hh, hμ]
    exact integral_prod_mul (fun x => (u x)^2) (fun y => (q y)^2)
  have hnorm : (∫ x, (u x)^2 ∂w) = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun _ => by simp [pow_two])
  obtain ⟨h₁,-,hi⟩ := DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr
  have hq (y : ℝ) (hy : 0 ≤ y) : (q y)^2 =
      if inverse then (rate*y/ν)⁻¹ else rate*y/ν := by
    have hm : 0 ≤ rate*y/ν := div_nonneg (mul_nonneg hr.le hy) (by linarith)
    cases inverse <;> simp [q, inv_pow, Real.sq_sqrt hm]
  have hq' := integral_congr_ae ((ae_nonneg_gammaMeasure ν rate).mono fun y hy => hq y hy)
  rw [he, hnorm, hq']
  cases inverse
  · simp only [Bool.false_eq_true, ↓reduceIte, h₁, one_pow, one_mul, mul_one, le_refl]
  · simp only [↓reduceIte, hi, Real.sq_sqrt (show 0 ≤ ν/(ν-1) by positivity), mul_comm, le_refl]

/-- The principal part tested against the actual price gradient retains
the centered coercivity margin up to the crossed first-moment transport
cost. -/
theorem cirClosedPrincipalTransport_garding {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false))
    (hu : cirClosedEnergyMarginal hν hr j false u = 0)
    {a ξ r C : ℝ} (ha : 0 ≤ a) (hr₁ : r ≤ 1)
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ 1 ρ) (hρb : ∀ x, |ρ x| ≤ r)
    (hC : ∀ x, |ρ x*Real.sqrt a*ξ*Real.sqrt (rate/ν)| +
      |deriv (fun t => ρ t*Real.sqrt a*ξ*Real.sqrt (rate/ν)) x| ≤ C) :
    let μ := cirEnergyMeasure ν rate j false
    let X := cirClosedEnergyGraph_component ν rate μ 1 u
    let Y := cirClosedEnergyGraph_component ν rate μ 2 u
    let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0 u
    let kx := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1 u
    let R := X-cirRankOneFactorLift hν hr j false false kx
    (1-r)/2*(a*((ν-1)/ν)*‖X‖^2+ξ^2*‖Y‖^2) - C*ν/2*‖k‖^2 ≤
      ∫ z, a/2*R z*X z + ρ z.1*Real.sqrt a*ξ*Y z*X z + ξ^2/2*(Y z)^2 ∂μ := by
  intro μ X Y k kx R
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let T := cirRankOneFactorLift hν hr j false false kx
  let γ₀ (z : ℝ × ℝ) := ρ z.1 * Real.sqrt a * ξ
  let c (x : ℝ) := ρ x * Real.sqrt a * ξ * Real.sqrt (rate/ν)
  let F (z : ℝ × ℝ) := a/2*(R z)^2+γ₀ z*R z*Y z+ξ^2/2*(Y z)^2
  let P (z : ℝ × ℝ) := a/2*(R z*T z)
  let Q (z : ℝ × ℝ) := γ₀ z*(Y z*T z)
  have hc : ContDiff ℝ 1 c := ((hρ.mul contDiff_const).mul contDiff_const).mul contDiff_const
  have hγ : Continuous γ₀ :=
    ((hρ.continuous.comp continuous_fst).mul continuous_const).mul continuous_const
  have hγb : ∀ᵐ z ∂μ, ‖γ₀ z‖ ≤ r*Real.sqrt a*|ξ| := ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]
    change |ρ z.1 * Real.sqrt a * ξ| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hρb z.1) (Real.sqrt_nonneg _))
      (abs_nonneg _)
  have iP : Integrable P μ := ((Lp.memLp R).integrable_mul (Lp.memLp T)).const_mul _
  have iQ : Integrable Q μ := ((Lp.memLp Y).integrable_mul (Lp.memLp T)).bdd_mul
    hγ.aestronglyMeasurable hγb
  have iCr : Integrable (fun z => γ₀ z*R z*Y z) μ :=
    (((Lp.memLp R).integrable_mul (Lp.memLp Y)).bdd_mul hγ.aestronglyMeasurable hγb).congr
      (ae_of_all _ fun z => by change γ₀ z*(R z*Y z) = γ₀ z*R z*Y z; exact (mul_assoc _ _ _).symm)
  have iF : Integrable F μ := (((Lp.memLp R).integrable_sq.const_mul _).add iCr).add
    ((Lp.memLp Y).integrable_sq.const_mul _)
  have hT : T =ᵐ[μ] fun z => kx z.1*Real.sqrt (rate*z.2/ν) := cirRankOneFactorLift_ae hν hr j false false kx
  have hz := cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false
  have hQ : (∫ z, Q z ∂μ) = ∫ x, (c x*ν)*k x*kx x ∂w := by
    have hEq : Q =ᵐ[μ] fun z => c z.1*Y z*Real.sqrt z.2*kx z.1 := by
      filter_upwards [hT, hz] with z ht hp
      rw [show Q z = γ₀ z*(Y z*T z) from rfl, ht,
        show rate*z.2/ν = (rate/ν)*z.2 by ring,
        Real.sqrt_mul (div_nonneg hr.le (by linarith))]
      dsimp [c, γ₀]
      ring
    exact (integral_congr_ae hEq).trans (cirClosedCentered_covariance_cross_eq hν hr j u hu c hc.continuous.measurable
      (fun x => (le_add_of_nonneg_right (abs_nonneg _)).trans (hC x)))
  have hP : (∫ z, P z ∂μ) = 0 := by
    change (∫ z, a/2*(R z*T z) ∂μ) = 0
    rw [integral_const_mul, cirCenteredHorizontalLift_orthogonal hν hr j u, mul_zero]
  have hSum : (∫ z, a/2*R z*X z + ρ z.1*Real.sqrt a*ξ*Y z*X z + ξ^2/2*(Y z)^2 ∂μ) =
      (∫ z, F z ∂μ) + (∫ z, (c z*ν)*k z*kx z ∂w) := by
    have hEq : (fun z => a/2*R z*X z + γ₀ z*Y z*X z + ξ^2/2*(Y z)^2) =ᵐ[μ] fun z =>
        F z + P z + Q z := by
      filter_upwards [Lp.coeFn_sub X T] with z hz'
      change R z = _ at hz'
      dsimp only [F, P, Q]
      simp only [Pi.sub_apply] at hz'
      rw [hz']
      ring
    change (∫ z, a/2*R z*X z + γ₀ z*Y z*X z + ξ^2/2*(Y z)^2 ∂μ) = _
    rw [integral_congr_ae hEq, integral_add (f := fun z => F z + P z) (g := Q) (iF.add iP) iQ,
      integral_add iF iP, hP, add_zero, hQ]
  have hF := cirClosedCenteredPrincipal_coercivity hν hr j u hu (ξ := ξ) ha hr₁
    (hρ.continuous.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun z => hρb z.1)
  have hC' := cirClosedRankOneTransport_bound hν hr j false c hc hC u
  have hLower := (neg_le_neg hC').trans (neg_abs_le _)
  rw [hSum]
  change _ ≤ ∫ z, F z ∂μ at hF
  linarith only [hF, hLower]

/-- When the price test is corrected by its relative score, the affine
rank-one term gives only a first-moment mass in the light centered graph. -/
theorem cirCenteredRankOneScore_eq {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false))
    (hu : cirClosedEnergyMarginal hν hr j false u = 0)
    {A B : ℝ → ℝ} {a b : ℝ}
    (hA : AEStronglyMeasurable A (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)))
    (hB : AEStronglyMeasurable B (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)))
    (ha : ∀ᵐ x ∂volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j), ‖A x‖ ≤ a)
    (hb : ∀ᵐ x ∂volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j), ‖B x‖ ≤ b) :
    let μ := cirEnergyMeasure ν rate j false
    let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
    let S := cirClosedEnergyGraph_component ν rate μ 0 u
    let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0 u
    (∫ z, (A z.1+B z.1*(rate*z.2/ν))*k z.1*S z ∂μ) =
      ∫ x, B x*(k x)^2 ∂w := by
  intro μ w S k
  let γ := gammaMeasure ν rate
  let m (y : ℝ) := rate*y/ν
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : μ = w.prod γ := cirLightEnergyMeasure_eq_prod ν rate j
  let T₁ : Lp ℝ 2 w := boundedRealLpMultiplier hA ha k
  let T₂ : Lp ℝ 2 w := boundedRealLpMultiplier hB hb k
  let ψ (_ : ℝ) := (1 : ℝ)
  have hψ : MemLp ψ 2 γ := memLp_const 1
  let M := cirClosedEnergyFactorMoment hν hr j false hψ 0 u
  have hM : M = 0 := by
    rw [← hu]
    apply Lp.ext
    filter_upwards [cirClosedEnergyFactorMoment_ae hν hr j false hψ 0 u,
      cirClosedEnergyMarginal_ae hν hr j false u] with x hx hy
    exact hx.trans (by simpa only [ψ, one_mul] using hy.symm)
  have hs : MemLp (S : (ℝ × ℝ) → ℝ) 2 (w.prod γ) := hμ ▸ Lp.memLp S
  have t₁ : ∀ᵐ x ∂w, T₁ x = A x*k x := boundedRealLpMultiplier_ae hA ha k
  have t₂ : ∀ᵐ x ∂w, T₂ x = B x*k x := boundedRealLpMultiplier_ae hB hb k
  let P (z : ℝ × ℝ) := T₁ z.1*ψ z.2*S z
  let Q (z : ℝ × ℝ) := T₂ z.1*m z.2*S z
  have iP : Integrable P μ := by
    rw [hμ]
    let G := productL2TensorRight w hψ T₁
    refine ((Lp.memLp G).integrable_mul hs).congr ?_
    filter_upwards [productL2TensorRight_ae w hψ T₁] with z hz
    change G z = _ at hz
    change G z*S z = P z
    rw [hz]
  have iQ : Integrable Q μ := by
    rw [hμ]
    let h := (cirGammaFactorMoment_memLp hν hr).1
    let G := productL2TensorRight w h T₂
    refine ((Lp.memLp G).integrable_mul hs).congr ?_
    filter_upwards [productL2TensorRight_ae w h T₂] with z hz
    change G z = _ at hz
    change G z*S z = Q z
    rw [hz]
  have hEq : (fun z => (A z.1+B z.1*m z.2)*k z.1*S z) =ᵐ[μ] fun z => P z+Q z := by
    exact (Measure.absolutelyContinuous_of_le hμ.le).ae_le (show
      (fun z => (A z.1+B z.1*m z.2)*k z.1*S z) =ᵐ[w.prod γ] fun z => P z+Q z from by
      filter_upwards [Measure.quasiMeasurePreserving_fst (μ := w) (ν := γ) |>.ae t₁,
        Measure.quasiMeasurePreserving_fst (μ := w) (ν := γ) |>.ae t₂] with z hz₁ hz₂
      change T₁ z.1 = _ at hz₁
      change T₂ z.1 = _ at hz₂
      dsimp only [P, Q, ψ]
      rw [hz₁, hz₂]
      ring)
  have eP : (∫ z, P z ∂μ) = 0 := by
    change (∫ z, T₁ z.1*ψ z.2*S z ∂μ) = _
    rw [cirClosedFactorMoment_integral_pairing hν hr j u hψ 0 T₁]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    have he : M =ᵐ[w] (0 : ℝ → ℝ) := by rw [hM]; exact Lp.coeFn_zero ℝ 2 w
    filter_upwards [he] with x hx
    change M x = 0 at hx
    change T₁ x*M x = _
    rw [hx, mul_zero]
  have eQ : (∫ z, Q z ∂μ) = ∫ x, B x*(k x)^2 ∂w := by
    change (∫ z, T₂ z.1*m z.2*S z ∂μ) = _
    rw [cirClosedFactorMoment_integral_pairing hν hr j u (cirGammaFactorMoment_memLp hν hr).1 0 T₂]
    apply integral_congr_ae
    filter_upwards [t₂] with x hx
    change T₂ x*k x = _
    rw [hx]
    ring
  change (∫ z, (A z.1+B z.1*m z.2)*k z.1*S z ∂μ) = _
  rw [integral_congr_ae hEq, integral_add iP iQ, eP, eQ, zero_add]

/-- A bounded real coefficient in a bilinear pivot pairing obeys the
quadratic Young estimate with an arbitrary positive fraction. -/
theorem abs_integral_bounded_pivot_pairing_le
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (f g : Lp ℝ 2 μ) {b : Z → ℝ} {B ε : ℝ}
    (hb : AEStronglyMeasurable b μ) (hB : ∀ᵐ z ∂μ, |b z| ≤ B)
    (hε : 0 < ε) :
    |∫ z, b z*f z*g z ∂μ| ≤
      ε*(∫ z, (f z)^2 ∂μ)+(B^2/(4*ε))*(∫ z, (g z)^2 ∂μ) := by
  have iF := (Lp.memLp f).integrable_sq
  have iG := (Lp.memLp g).integrable_sq
  have iM := ((Lp.memLp f).integrable_mul (Lp.memLp g)).bdd_mul hb (by
    simpa only [Real.norm_eq_abs] using hB)
  have i : Integrable (fun z => b z*f z*g z) μ := iM.congr (ae_of_all _ fun z => by
    change b z*(f z*g z) = b z*f z*g z
    rw [mul_assoc])
  have hp : ∀ᵐ z ∂μ, |b z*f z*g z| ≤ ε*(f z)^2+(B^2/(4*ε))*(g z)^2 := by
    filter_upwards [hB] with z hz
    have h := mul_le_mul_of_nonneg_right hz (mul_nonneg (abs_nonneg (f z)) (abs_nonneg (g z)))
    rw [abs_mul, abs_mul, mul_assoc]
    refine h.trans ?_
    have he : ε * (ε * (f z)^2 + (B^2/(4*ε))*(g z)^2) =
        ε^2*(f z)^2+B^2/4*(g z)^2 := by
      field_simp [hε.ne']
    have hy := sq_nonneg (ε*|f z|-B*|g z|/2)
    rw [sub_sq, mul_pow, sq_abs, div_pow, mul_pow, sq_abs] at hy
    apply le_of_mul_le_mul_right _ hε
    rw [mul_comm (ε*(f z)^2 + (B^2/(4*ε))*(g z)^2) ε, he]
    nlinarith only [hy]
  have hInt := integral_mono_ae i.norm
    ((iF.const_mul ε).add (iG.const_mul (B^2/(4*ε)))) (hp.mono fun z hz => by
      change ‖b z*f z*g z‖ ≤ _
      rw [Real.norm_eq_abs]
      exact hz)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (iF.const_mul ε) (iG.const_mul (B^2/(4*ε)))]
  exact abs_integral_le_integral_abs.trans (by simpa only [Real.norm_eq_abs, Pi.add_apply] using hInt)

/-- The price-score pairing of an affine state current has only mass and
first-factor-moment costs, since its two square-root weights cancel. -/
theorem cirAffineHorizontalFlux_score_bound {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {a b L : ℝ × ℝ → ℝ} {A B C : ℝ}
    (ha : AEStronglyMeasurable a (cirEnergyMeasure ν rate j heavy))
    (hb : AEStronglyMeasurable b (cirEnergyMeasure ν rate j heavy))
    (hL : AEStronglyMeasurable L (cirEnergyMeasure ν rate j heavy))
    (hA : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖a z‖ ≤ A)
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖b z‖ ≤ B)
    (hC : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖L z‖ ≤ C)
    (hC₀ : 0 ≤ C)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let S := cirClosedEnergyGraph_component ν rate μ 0 u
    let T := cirAffineHorizontalFlux hν hr j heavy ha hb hA hB u
    |∫ z, T z*L z*(Real.sqrt (rate*z.2/ν)*S z) ∂μ| ≤
      C*A*(∫ z, (S z)^2 ∂μ)+C*B*(∫ z, z.2*(S z)^2 ∂μ) := by
  intro μ S T
  let H := cirClosedEnergyGraph_hardyMul hν hr j heavy false u
  have hy := cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy
  have hH : H =ᵐ[μ] fun z => Real.sqrt z.2*S z :=
    cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u
  have iS := (Lp.memLp S).integrable_sq
  have iH : Integrable (fun z => z.2*(S z)^2) μ := ((Lp.memLp H).integrable_sq).congr (by
    filter_upwards [hH, hy] with z hz hpos
    rw [hz, mul_pow, Real.sq_sqrt hpos.le])
  let f (z : ℝ × ℝ) := T z*L z*(Real.sqrt (rate*z.2/ν)*S z)
  have hf : f =ᵐ[μ] fun z => L z*(a z+b z*z.2)*(S z)^2 := by
    filter_upwards [cirAffineHorizontalFlux_ae hν hr j heavy ha hb hA hB u, hy] with z ht hz
    change T z = (a z+b z*z.2)*S z/Real.sqrt (rate*z.2/ν) at ht
    have hp : Real.sqrt (rate*z.2/ν) ≠ 0 := (Real.sqrt_pos.2 (div_pos (mul_pos hr hz) (by linarith))).ne'
    dsimp only [f]
    rw [ht]
    field_simp [hp]
  have hPt : ∀ᵐ z ∂μ, |f z| ≤ C*A*(S z)^2+C*B*(z.2*(S z)^2) := by
    filter_upwards [hf, hA, hB, hC, hy] with z hz ha' hb' hc' hy'
    rw [Real.norm_eq_abs] at ha' hb' hc'
    rw [hz]
    simp only [abs_mul, abs_of_nonneg (sq_nonneg (S z))]
    have hTail : |a z+b z*z.2| ≤ A+B*z.2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hy']
      exact add_le_add ha' (mul_le_mul_of_nonneg_right hb' hy'.le)
    calc
      _ ≤ (C*(A+B*z.2))*(S z)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc' hTail (abs_nonneg _) hC₀) (sq_nonneg _)
      _ = _ := by ring
  have hSqrt : Continuous (fun z : ℝ × ℝ => Real.sqrt (rate*z.2/ν)) := by fun_prop
  have hi : Integrable f μ := ((iS.const_mul (C*A)).add (iH.const_mul (C*B))).mono'
    (((Lp.aestronglyMeasurable T).mul hL).mul
      (hSqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable S))) (hPt.mono fun z hz => by
      change ‖f z‖ ≤ _
      rw [Real.norm_eq_abs]
      exact hz)
  have hI := integral_mono_ae hi.norm ((iS.const_mul (C*A)).add (iH.const_mul (C*B)))
    (hPt.mono fun z hz => by
      change ‖f z‖ ≤ _
      rw [Real.norm_eq_abs]
      exact hz)
  change |∫ z, f z ∂μ| ≤ _
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (iS.const_mul (C*A)) (iH.const_mul (C*B))]
  exact abs_integral_le_integral_abs.trans (by simpa only [Real.norm_eq_abs, Pi.add_apply] using hI)

end DufetelleMath.MathematicalFinance
