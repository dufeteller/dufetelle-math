/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryEnergyBudgets

/-! Lower-order flux pairings for the stationary CIR energy inequality. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- The affine rank-one lift tested against the price gradient uses a
freely chosen part of its dissipative energy and costs only state mass. -/
theorem cirRankOneHorizontalFlux_gradient_bound {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    {b c : ℝ × ℝ → ℝ} {B C ε : ℝ}
    (hb : AEStronglyMeasurable b (cirEnergyMeasure ν rate j false))
    (hc : AEStronglyMeasurable c (cirEnergyMeasure ν rate j false))
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j false, ‖b z‖ ≤ B)
    (hC : ∀ᵐ z ∂cirEnergyMeasure ν rate j false, ‖c z‖ ≤ C)
    (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C) (hε : 0 < ε)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)) :
    let μ := cirEnergyMeasure ν rate j false
    let S := cirClosedEnergyGraph_component ν rate μ 0 u
    let X := cirClosedEnergyGraph_component ν rate μ 1 u
    let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0 u
    let I := cirRankOneFactorLift hν hr j false true k
    let D := cirRankOneFactorLift hν hr j false false k
    let R := boundedRealLpMultiplier hb hB I + boundedRealLpMultiplier hc hC D
    |⟪R, X⟫_ℝ| ≤ ε*‖X‖^2 +
      ((B*Real.sqrt (ν/(ν-1))+C)^2*(1+1/ν)/(4*ε))*‖S‖^2 := by
  intro μ S X k I D R
  let K := (B*Real.sqrt (ν/(ν-1))+C)*Real.sqrt (1+1/ν)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hi : ‖I‖ ≤ Real.sqrt (ν/(ν-1))*‖k‖ :=
    cirRankOneFactorLift_light_norm_le hν hr j true k
  have hd : ‖D‖ ≤ ‖k‖ := by
    simpa using cirRankOneFactorLift_light_norm_le hν hr j false k
  have hk : ‖k‖ ≤ Real.sqrt (1+1/ν)*‖S‖ :=
    (cirClosedEnergyNormalizedMoments_norm_le hν hr j false u).1
  have hbI : ‖boundedRealLpMultiplier hb hB I‖ ≤ B*(Real.sqrt (ν/(ν-1))*‖k‖) :=
    ((boundedRealLpMultiplier hb hB).le_opNorm I).trans
      (mul_le_mul (norm_boundedRealLpMultiplier_le hb hB₀ hB) hi (norm_nonneg _) hB₀)
  have hcD : ‖boundedRealLpMultiplier hc hC D‖ ≤ C*‖k‖ :=
    ((boundedRealLpMultiplier hc hC).le_opNorm D).trans
      (mul_le_mul (norm_boundedRealLpMultiplier_le hc hC₀ hC) hd (norm_nonneg _) hC₀)
  have hn : ‖R‖ ≤ K*‖S‖ := calc
    _ ≤ B*(Real.sqrt (ν/(ν-1))*‖k‖)+C*‖k‖ := (norm_add_le _ _).trans (add_le_add hbI hcD)
    _ = (B*Real.sqrt (ν/(ν-1))+C)*‖k‖ := by ring
    _ ≤ (B*Real.sqrt (ν/(ν-1))+C)*(Real.sqrt (1+1/ν)*‖S‖) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = K*‖S‖ := by dsimp [K]; ring
  have hp : |⟪R, X⟫_ℝ| ≤ K*‖S‖*‖X‖ :=
    (abs_real_inner_le_norm R X).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  refine hp.trans ?_
  have hKsq : K^2 = (B*Real.sqrt (ν/(ν-1))+C)^2*(1+1/ν) := by
    rw [show K = (B*Real.sqrt (ν/(ν-1))+C)*Real.sqrt (1+1/ν) from rfl,
      mul_pow, Real.sq_sqrt (by positivity)]
  rw [← hKsq]
  apply le_of_mul_le_mul_right _ (show 0 < 4*ε by positivity)
  have hCalc :
    (ε*‖X‖^2 + K^2/(4*ε)*‖S‖^2)*(4*ε) = 4*ε^2*‖X‖^2+K^2*‖S‖^2 := by
    field_simp [hε.ne']
  rw [hCalc]
  nlinarith only [sq_nonneg (2*ε*‖X‖-K*‖S‖)]

/-- Testing the principal price and covariance currents against a bounded
score uses prescribed fractions of the two derivative energies. Its
remaining cost is proportional to variance and the first factor moment. -/
theorem cirPrincipalPriceScore_bound_of_horizontalNorm {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {a ξ r L₀ εx εy : ℝ} (ha : 0 < a) (hr₀ : 0 ≤ r)
    (hεx : 0 < εx) (hεy : 0 < εy)
    (ρ L : ℝ × ℝ → ℝ)
    (hρ : AEStronglyMeasurable ρ (cirEnergyMeasure ν rate j heavy))
    (hL : AEStronglyMeasurable L (cirEnergyMeasure ν rate j heavy))
    (hρb : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, |ρ z| ≤ r)
    (hLb : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, |L z| ≤ L₀)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    (R : Lp ℝ 2 (cirEnergyMeasure ν rate j heavy))
    (hRx : ‖R‖ ≤ 2*‖cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 1 u‖) :
    let μ := cirEnergyMeasure ν rate j heavy
    let S := cirClosedEnergyGraph_component ν rate μ 0 u
    let X := cirClosedEnergyGraph_component ν rate μ 1 u
    let Y := cirClosedEnergyGraph_component ν rate μ 2 u
    let H := cirClosedEnergyGraph_hardyMul hν hr j heavy false u
    |∫ z, (a/2*R z+ρ z*Real.sqrt a*ξ*Y z)*L z*(Real.sqrt (rate*z.2/ν)*S z) ∂μ| ≤
      a*εx*‖X‖^2+εy*‖Y‖^2 +
        a*(L₀^2*(rate/ν)/(4*εx)+r^2*ξ^2*L₀^2*(rate/ν)/(4*εy))*‖H‖^2 := by
  intro μ S X Y H
  let d := Real.sqrt (rate/ν)
  let b (z : ℝ × ℝ) := a/2*L z*d
  let c (z : ℝ × ℝ) := ρ z*Real.sqrt a*ξ*L z*d
  let B := a/2*L₀*d
  let C := r*Real.sqrt a * |ξ| * L₀*d
  have hd : d^2 = rate/ν := Real.sq_sqrt (div_nonneg hr.le (by linarith))
  have hb : AEStronglyMeasurable b μ := (hL.const_mul _).mul_const _
  have hc : AEStronglyMeasurable c μ := (((hρ.mul_const _).mul_const _).mul hL).mul_const _
  have hB : ∀ᵐ z ∂μ, ‖b z‖ ≤ B := by
    filter_upwards [hLb] with z hz
    rw [Real.norm_eq_abs, show b z = a/2*L z*d from rfl, abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ a/2 by positivity), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity)) (Real.sqrt_nonneg _)
  have hC : ∀ᵐ z ∂μ, ‖c z‖ ≤ C := by
    filter_upwards [hρb, hLb] with z hρ' hL'
    rw [Real.norm_eq_abs, show c z = ρ z*Real.sqrt a*ξ*L z*d from rfl,
      abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg a),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ' (Real.sqrt_nonneg _)) (abs_nonneg _))
        hL' (abs_nonneg _) (by positivity)) (Real.sqrt_nonneg _)
  have hF : (fun z => (a/2*R z+ρ z*Real.sqrt a*ξ*Y z)*L z*(Real.sqrt (rate*z.2/ν)*S z))
      =ᵐ[μ] fun z => b z*R z*H z+c z*Y z*H z := by
    filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u] with z hz
    change H z = Real.sqrt z.2*S z at hz
    rw [hz, show rate*z.2/ν = (rate/ν)*z.2 by ring,
      Real.sqrt_mul (div_nonneg hr.le (by linarith))]
    dsimp [b, c, d]
    ring
  have iR : Integrable (fun z => b z*R z*H z) μ :=
    (((Lp.memLp R).integrable_mul (Lp.memLp H)).bdd_mul hb hB).congr
      (ae_of_all _ fun z => (mul_assoc (b z) (R z) (H z)).symm)
  have iY : Integrable (fun z => c z*Y z*H z) μ :=
    (((Lp.memLp Y).integrable_mul (Lp.memLp H)).bdd_mul hc hC).congr
      (ae_of_all _ fun z => (mul_assoc (c z) (Y z) (H z)).symm)
  have hI (q : Lp ℝ 2 μ) : (∫ z, (q z)^2 ∂μ) = ‖q‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun z => by simp [pow_two])
  have hx := abs_integral_bounded_pivot_pairing_le R H hb
    (hB.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
    (show 0 < a*εx/4 by positivity)
  have hy := abs_integral_bounded_pivot_pairing_le Y H hc
    (hC.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz) hεy
  rw [hI, hI] at hx hy
  have hR₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg R) hRx 2) (show 0 ≤ a*εx/4 by positivity)
  have hB₂ : B^2/(4*(a*εx/4)) = a*(L₀^2*(rate/ν)/(4*εx)) := by
    dsimp only [B]
    rw [mul_pow, mul_pow, hd]
    field_simp [ha.ne', hεx.ne']
    ring
  have hC₂ : C^2/(4*εy) = a*(r^2*ξ^2*L₀^2*(rate/ν)/(4*εy)) := by
    dsimp only [C]
    simp only [mul_pow, Real.sq_sqrt ha.le, sq_abs, hd]
    ring
  rw [integral_congr_ae hF, integral_add iR iY]
  refine (abs_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  rw [hB₂, hC₂]
  nlinarith only [hR₂]

/-- Testing the principal price and covariance currents against a bounded
score uses prescribed fractions of the two derivative energies. Its
remaining cost is proportional to variance and the first factor moment. -/
theorem cirPrincipalPriceScore_bound {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    {a ξ r L₀ εx εy : ℝ} (ha : 0 < a) (hr₀ : 0 ≤ r)
    (hεx : 0 < εx) (hεy : 0 < εy)
    (ρ L : ℝ × ℝ → ℝ)
    (hρ : AEStronglyMeasurable ρ (cirEnergyMeasure ν rate j false))
    (hL : AEStronglyMeasurable L (cirEnergyMeasure ν rate j false))
    (hρb : ∀ᵐ z ∂cirEnergyMeasure ν rate j false, |ρ z| ≤ r)
    (hLb : ∀ᵐ z ∂cirEnergyMeasure ν rate j false, |L z| ≤ L₀)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)) :
    let μ := cirEnergyMeasure ν rate j false
    let S := cirClosedEnergyGraph_component ν rate μ 0 u
    let X := cirClosedEnergyGraph_component ν rate μ 1 u
    let Y := cirClosedEnergyGraph_component ν rate μ 2 u
    let H := cirClosedEnergyGraph_hardyMul hν hr j false false u
    let kx := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1 u
    let R := X-cirRankOneFactorLift hν hr j false false kx
    |∫ z, (a/2*R z+ρ z*Real.sqrt a*ξ*Y z)*L z*(Real.sqrt (rate*z.2/ν)*S z) ∂μ| ≤
      a*εx*‖X‖^2+εy*‖Y‖^2 +
        a*(L₀^2*(rate/ν)/(4*εx)+r^2*ξ^2*L₀^2*(rate/ν)/(4*εy))*‖H‖^2 := by
  intro μ S X Y H kx R
  have hRx : ‖R‖ ≤ 2*‖X‖ := by
    refine (norm_sub_le _ _).trans ?_
    have h := (cirRankOneFactorLift_light_norm_le hν hr j false kx).trans
      (show (if false then Real.sqrt (ν/(ν-1)) else 1)*‖kx‖ ≤ ‖X‖ from by
        simpa using (cirClosedEnergyNormalizedMoments_norm_le hν hr j false u).2)
    linarith only [h]
  exact cirPrincipalPriceScore_bound_of_horizontalNorm hν hr j false ha hr₀ hεx hεy
    ρ L hρ hL hρb hLb u R hRx

/-- The centered affine rank-one price-score term is a bounded
multiplication on the first gamma moment. -/
theorem cirCenteredRankOnePriceScore_bound {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (P Q L : ℝ → ℝ) (hP : Continuous P) (hQ : Continuous Q) (hL : Continuous L)
    {P₀ Q₀ L₀ : ℝ} (hPb : ∀ x, |P x| ≤ P₀) (hQb : ∀ x, |Q x| ≤ Q₀)
    (hLb : ∀ x, |L x| ≤ L₀)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false))
    (hu : cirClosedEnergyMarginal hν hr j false u = 0) :
    let μ := cirEnergyMeasure ν rate j false
    let S := cirClosedEnergyGraph_component ν rate μ 0 u
    let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0 u
    |∫ z, (L z.1*P z.1+L z.1*Q z.1*(rate*z.2/ν))*k z.1*S z ∂μ| ≤
      L₀*Q₀*(1+1/ν)*‖S‖^2 := by
  intro μ S k
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let p (x : ℝ) := L x*P x
  let q (x : ℝ) := L x*Q x
  have hL₀ : 0 ≤ L₀ := (abs_nonneg (L 0)).trans (hLb 0)
  have hQ₀ : 0 ≤ Q₀ := (abs_nonneg (Q 0)).trans (hQb 0)
  have hPb' (x : ℝ) : ‖p x‖ ≤ L₀*P₀ := by
    rw [Real.norm_eq_abs, show p x = L x*P x from rfl, abs_mul]
    exact mul_le_mul (hLb x) (hPb x) (abs_nonneg _) hL₀
  have hQb' (x : ℝ) : ‖q x‖ ≤ L₀*Q₀ := by
    rw [Real.norm_eq_abs, show q x = L x*Q x from rfl, abs_mul]
    exact mul_le_mul (hLb x) (hQb x) (abs_nonneg _) hL₀
  have hq : AEStronglyMeasurable q w := (hL.mul hQ).aestronglyMeasurable
  have hEq := cirCenteredRankOneScore_eq hν hr j u hu (A := p) (B := q)
    (hL.mul hP).aestronglyMeasurable hq
    (ae_of_all _ hPb') (ae_of_all _ hQb')
  change (∫ z, (p z.1+q z.1*(rate*z.2/ν))*k z.1*S z ∂μ) = ∫ x, q x*(k x)^2 ∂w at hEq
  change |∫ z, (p z.1+q z.1*(rate*z.2/ν))*k z.1*S z ∂μ| ≤ _
  rw [hEq]
  have ik : Integrable (fun x => (k x)^2) w := (Lp.memLp k).integrable_sq
  have iq : Integrable (fun x => q x*(k x)^2) w := ik.bdd_mul hq (ae_of_all _ hQb')
  have hPoint (x : ℝ) : |q x*(k x)^2| ≤ (L₀*Q₀)*(k x)^2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (k x))]
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hQb' x) (sq_nonneg _)
  have hInt : |∫ x, q x*(k x)^2 ∂w| ≤ (L₀*Q₀)*(∫ x, (k x)^2 ∂w) := by
    rw [← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (integral_mono iq.abs (ik.const_mul _) hPoint)
  have hNorm : (∫ x, (k x)^2 ∂w) = ‖k‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [pow_two])
  have hk := (cirClosedEnergyNormalizedMoments_norm_le hν hr j false u).1
  have hSq := pow_le_pow_left₀ (norm_nonneg k) hk 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hSq
  rw [hNorm] at hInt
  exact hInt.trans ((mul_le_mul_of_nonneg_left hSq (mul_nonneg hL₀ hQ₀)).trans_eq (by ring))

end DufetelleMath.MathematicalFinance
