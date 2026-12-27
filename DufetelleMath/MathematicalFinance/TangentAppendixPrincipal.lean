/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHigherSobolev
import DufetelleMath.MathematicalFinance.TangentEnergyEstimate
import DufetelleMath.MathematicalFinance.TangentSpatialCommutators
import Foundations.Analysis.DissipativeEnergyBudget

/-! Explicit principal coercivity and coefficient aggregation for Appendix A. -/

open MeasureTheory Set LSV
open scoped ENNReal ContDiff

namespace DufetelleMath.MathematicalFinance

/-- The conservative coefficient in Appendix A, given bounds for the
weight, principal flux, remainder, source and the two extra terms. -/
def tangentAppendixEnergyCoefficient (W P R c C τ : ℝ) : ℝ :=
  2 * (1 + W) * (1 + P + R + c) + C + τ + 1

/-- The tested source, weight and flux bounds give the differential
inequality used by the dissipative energy absorption lemma. -/
theorem tangent_appendix_energy_budget_of_terms {W P R c C τ A D F e g : ℝ}
    (hW : 0 ≤ W) (hP : 0 ≤ P) (hR : 0 ≤ R) (hc : 0 ≤ c) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (h : e / 2 + g * D ^ 2 ≤
      C * A * D + W * A * (2 * P * D + R * A) + W * R * A * D + 2 * c * W * F * (A + D) + τ * A ^ 2) :
    e / 2 + g * D ^ 2 ≤ tangentAppendixEnergyCoefficient W P R c C τ *
      (A ^ 2 + A * D + (A + D) * F) := by
  let K := tangentAppendixEnergyCoefficient W P R c C τ
  have hw (X : ℝ) (hX : 0 ≤ X) (hle : X ≤ 2 * (1 + P + R + c)) :
      W * X ≤ 2 * (1 + W) * (1 + P + R + c) := calc
    _ ≤ (1 + W) * X := mul_le_mul_of_nonneg_right (by linarith) hX
    _ ≤ (1 + W) * (2 * (1 + P + R + c)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by ring
  have hK₁ : W * R + τ ≤ K := by
    have hwr := hw R hR (by linarith only [hP,hR,hc])
    dsimp only [K, tangentAppendixEnergyCoefficient]
    linarith only [hwr,hC]
  have hK₂ : C + W * (2 * P + R) ≤ K := by
    have hwpr := hw (2 * P + R) (by positivity) (by linarith only [hR,hc])
    dsimp only [K, tangentAppendixEnergyCoefficient]
    linarith only [hwpr,hτ]
  have hK₃ : 2 * c * W ≤ K := by
    have hwc := hw (2 * c) (by positivity) (by linarith only [hP,hR])
    rw [mul_comm] at hwc
    dsimp only [K, tangentAppendixEnergyCoefficient]
    linarith only [hwc,hC,hτ]
  calc
    _ ≤ _ := h
    _ = (W * R + τ) * A ^ 2 + (C + W * (2 * P + R)) * (A * D) + 2 * c * W * ((A + D) * F) := by ring
    _ ≤ K * A ^ 2 + K * (A * D) + K * ((A + D) * F) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hK₁ (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hK₂ (mul_nonneg hA hD)))
        (mul_le_mul_of_nonneg_right hK₃ (mul_nonneg (add_nonneg hA hD) hF))
    _ = _ := by ring

/-- The factor retained in the Appendix A gradient estimate before the
mixed correction is moved to the lower-order budget. -/
noncomputable def tangentAppendixGradientCoefficient (α P a₀ m₀ J₀ η₀ : ℝ) : ℝ :=
  α / (2 * P) * min (a₀ * m₀ / J₀) (η₀ ^ 2)

/-- The two centred fibre energies control the unweighted gradient with
the manuscript's coefficient when the mixed correction is kept separate. -/
theorem tangent_appendix_gradient_budget {α P a₀ a m₀ J₀ η₀ X Y V W : ℝ}
    (hα : 0 ≤ α) (hP : 0 < P) (hJ : 0 < J₀) (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hV : 0 ≤ V)
    (hx : m₀ * X ≤ P * J₀ * V) (hy : η₀ ^ 2 * Y ≤ P * W) :
    tangentAppendixGradientCoefficient α P a₀ m₀ J₀ η₀ * (X + Y) ≤ α / 2 * (a * V + W) := by
  let β := min (a₀ * m₀ / J₀) (η₀ ^ 2)
  have bx : β * X ≤ P * (a * V) := calc
    _ ≤ (a₀ * m₀ / J₀) * X := mul_le_mul_of_nonneg_right (min_le_left _ _) hX
    _ = a₀ / J₀ * (m₀ * X) := by ring
    _ ≤ a₀ / J₀ * (P * J₀ * V) := mul_le_mul_of_nonneg_left hx (div_nonneg ha₀ hJ.le)
    _ = P * (a₀ * V) := by field_simp [hJ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hV) hP.le
  have by' : β * Y ≤ P * W := (mul_le_mul_of_nonneg_right (min_le_right _ _) hY).trans hy
  have hb : β * (X+Y) ≤ P * (a * V + W) := by rw [mul_add,mul_add]; exact add_le_add bx by'
  calc
    _ = (α / (2 * P)) * (β * (X + Y)) := by
      change (α / (2 * P) * β) * (X + Y) = _
      rw [mul_assoc]
    _ ≤ α / (2 * P) * (P * (a * V + W)) :=
      mul_le_mul_of_nonneg_left hb (div_nonneg hα (mul_nonneg (by norm_num) hP.le))
    _ = _ := by field_simp [hP.ne']


/-- The centred reference fibre retains the whole correlation coefficient
when its mixed correction is expressed by periodic integration by parts. -/
theorem tangent_normalized_fibre_principal_signed (π m η ρ u ux uy C' : ℝ → ℝ)
    (a ρmax : ℝ) (cπ : Continuous π) (cm : Continuous m)
    (cη : Continuous η) (cρ : Continuous ρ) (cux : Continuous ux) (cuy : Continuous uy)
    (cC' : Continuous C') (hπpos : ∀ y, 0 < π y) (hmpos : ∀ y, 0 < m y)
    (hπ₁ : ∫ y in (0 : ℝ)..1, π y = 1) (hm₁ : ∫ y in (0 : ℝ)..1, π y * m y = 1)
    (ha : 0 ≤ a) (hρ : ∀ y, |ρ y| ≤ ρmax)
    (hC : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (tangentMixedCoefficient a m η ρ) (C' y) y)
    (hu : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt u (uy y) y)
    (hCperiod : tangentMixedCoefficient a m η ρ 1 = tangentMixedCoefficient a m η ρ 0)
    (huperiod : u 1 = u 0) :
    let z := fun y => ux y / π y
    let w := fun y => uy y / π y
    let D := ∫ y in (0 : ℝ)..1, m y * ux y
    let V := ∫ y in (0 : ℝ)..1, π y * (m y * (z y - D)^2)
    let W := ∫ y in (0 : ℝ)..1, π y * (η y * w y)^2
    (1 - ρmax) / 2 * (a * V + W) ≤
      (∫ y in (0 : ℝ)..1, π y * tangentPrincipalDensity a m η ρ z w D y) +
        D * ∫ y in (0 : ℝ)..1, C' y * u y := by
  intro z w D V W
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  let μ := ν.withDensity (fun y => ENNReal.ofReal (π y))
  have i {F : ℝ → ℝ} (hF : Continuous F) : Integrable F μ := by
    apply (integrable_withDensity_iff cπ.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
    have hi : Integrable (fun y => F y * max (π y) 0) ν :=
      ((hF.mul (cπ.max continuous_const)).intervalIntegrable 0 1).1
    simpa only [ENNReal.toReal_ofReal', smul_eq_mul] using hi
  have int (F : ℝ → ℝ) : ∫ y, F y ∂μ = ∫ y in (0 : ℝ)..1, π y * F y := by
    rw [LSV.integral_withDensity_ofReal ν π cπ.aemeasurable (ae_of_all _ fun y => (hπpos y).le),
      intervalIntegral.integral_of_le zero_le_one]
  have intD : tangentTiltedMean μ m z = D := by
    unfold tangentTiltedMean
    rw [int]
    apply intervalIntegral.integral_congr
    intro y _
    change π y * (m y * (ux y / π y)) = m y * ux y
    field_simp [(hπpos y).ne']
  have cz : Continuous z := cux.div cπ fun y => (hπpos y).ne'
  have cw : Continuous w := cuy.div cπ fun y => (hπpos y).ne'
  have cC : Continuous (tangentMixedCoefficient a m η ρ) :=
    (cρ.mul (Real.continuous_sqrt.comp (continuous_const.mul cm))).mul cη
  have iV : Integrable (fun y => m y * (z y - tangentTiltedMean μ m z)^2) μ :=
    i (cm.mul ((cz.sub continuous_const).pow 2))
  have ic : Integrable (centredTangentDensity a m η ρ z w (tangentTiltedMean μ m z)) μ := by
    apply i
    unfold centredTangentDensity
    exact ((continuous_const.mul (cm.mul ((cz.sub continuous_const).pow 2))).add
      ((cC.mul (cz.sub continuous_const)).mul cw)).add (((cη.mul cw).pow 2).div_const 2)
  have h := tangentPrincipalDensity_coercive μ a ρmax m η ρ z w ha
    (ae_of_all _ fun y => (hmpos y).le) (ae_of_all _ hρ) (i cm) (i (cm.mul cz))
    ((tangent_normalized_fibre π m cπ (fun y => (hπpos y).le) hπ₁ hm₁).2)
    iV (i ((cη.mul cw).pow 2)) ic (i (cC.mul cw))
  dsimp only at h
  have hscore : (∫ y, tangentMixedCoefficient a m η ρ y * w y ∂μ) =
      ∫ y in (0 : ℝ)..1, tangentMixedCoefficient a m η ρ y * uy y :=
    integral_tangent_vertical_score 1 zero_le_one cπ.aemeasurable (ae_of_all _ hπpos)
  rw [intD, hscore, tangent_mixed_periodic zero_le_one hC hu (cC'.intervalIntegrable _ _)
    (cuy.intervalIntegrable _ _) hCperiod huperiod, int, int, int] at h
  rw [neg_mul, ← sub_eq_add_neg, sub_le_iff_le_add] at h
  exact h

/-- The absolute real pairing is bounded by the two L² norms. -/
theorem tangent_abs_integral_product_le {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {f g : Z → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    |∫ z, f z * g z ∂ν| ≤ lpNorm f 2 ν * lpNorm g 2 ν := by
  have hf' : MemLp f (ENNReal.ofReal 2) ν := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal 2) ν := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have norm_eq (v : Z → ℝ) (hv : AEStronglyMeasurable v ν) :
      lpNorm v 2 ν = (∫ z, ‖v z‖ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hv]
    norm_num
  rw [← norm_eq f hf.aestronglyMeasurable, ← norm_eq g hg.aestronglyMeasurable] at h
  calc
    _ ≤ ∫ z, |f z * g z| ∂ν := abs_integral_le_integral_abs
    _ = ∫ z, ‖f z‖ * ‖g z‖ ∂ν := by simp only [abs_mul, Real.norm_eq_abs]
    _ ≤ _ := h

set_option maxHeartbeats 1500000 in
/-- The Appendix A principal coercivity on the unit torus with the mixed
mean kept as a product of the state and gradient norms. `J₀` is a uniform
upper bound for the inverse weight mean on the price fibres. -/
theorem tangent_appendix_principal_torus (d : TorusLSVData) (hy : d.Ly = 1)
    (ρmax a₀ m₀ η₀ P J₀ M₀ M : ℝ) (hρmax : ρmax < 1)
    (hρ : ∀ z, |d.rho z| ≤ ρmax)
    (ha₀ : 0 < a₀) (hm₀ : 0 < m₀) (hη₀ : 0 < η₀) (hP : 0 < P) (hJ₀ : 0 < J₀)
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ d.a x)
    (hη : ∀ y ∈ Icc (0 : ℝ) 1, η₀ ≤ d.eta y)
    (hm : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, m₀ ≤ d.w z)
    (hπ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, d.p z / d.q z.1 ≤ P)
    (hJ : ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, (d.p (x,y) / d.q x) * (d.w (x,y))⁻¹) ≤ J₀)
    (hM₀ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |d.w z| ≤ M₀)
    (hM : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |partialY (fun z => d.rho z * Real.sqrt (d.aw z) * d.eta z.2) z| ≤ M)
    (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u 1 1)
    (hzero : marginal 1 u = 0) :
    let π := fun z : ℝ × ℝ => d.p z / d.q z.1
    let g₀ := tangentAppendixGradientCoefficient (1 - ρmax) P a₀ m₀ J₀ η₀
    let ν := rectangleMeasure 1 1
    0 < g₀ ∧
      g₀ * ((lpNorm (partialX u) 2 ν)^2 + (lpNorm (partialY u) 2 ν)^2) ≤
        (∫ z, (π z)⁻¹ * partialX u z * tangentPrincipalPriceCurrent d u z +
          (π z)⁻¹ * partialY u z * tangentPrincipalFactorCurrent d u z ∂ν) +
          M₀ * M * (lpNorm u 2 ν * lpNorm (partialX u) 2 ν) := by
  intro π g₀ ν
  let C := fun z : ℝ × ℝ => d.rho z * Real.sqrt (d.aw z) * d.eta z.2
  let ux := partialX u
  let uy := partialY u
  let D := fun x => marginal 1 (fun z => d.w z * ux z) x
  let X := fun z : ℝ × ℝ => d.aw z / 2 * (ux z - π z * D z.1) + C z * uy z
  let Y := tangentPrincipalFactorCurrent d u
  let E := fun z => (π z)⁻¹ * ux z * X z + (π z)⁻¹ * uy z * Y z
  let B := tangentFibreOperator 1 (partialY C) d.w ux
  have pπ (z : ℝ × ℝ) : 0 < π z := div_pos (d.pp z) (d.q_pos z.1)
  have sπ : ContDiff ℝ ∞ π := d.sp.div (d.smooth_q.comp contDiff_fst) fun z => (d.q_pos z.1).ne'
  have sC : ContDiff ℝ ∞ C :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have sx : ContDiff ℝ ∞ ux := smooth_partialX u su
  have sy : ContDiff ℝ ∞ uy := smooth_partialY u su
  have sD : ContDiff ℝ ∞ D := smooth_marginal 1 _ (d.smooth_w.mul sx)
  have sX : ContDiff ℝ ∞ X := ((d.smooth_aw.div_const 2).mul
    (sx.sub (sπ.mul (sD.comp contDiff_fst)))).add (sC.mul sy)
  have sY : ContDiff ℝ ∞ Y := (((d.seta.comp contDiff_snd).pow 2).div_const 2).mul sy
  have cE : Continuous E :=
    (((sπ.continuous.inv₀ fun z => (pπ z).ne').mul sx.continuous).mul sX.continuous).add
      (((sπ.continuous.inv₀ fun z => (pπ z).ne').mul sy.continuous).mul sY.continuous)
  have cCy := (smooth_partialY C sC).continuous
  have cB : Continuous B := cCy.mul (sD.continuous.comp continuous_fst)
  have pC : PeriodicXY C d.Lx d.Ly := (d.per_rho.mul (d.per_aw.map Real.sqrt)).mul
    (periodic_liftY d.eta d.Lx d.Ly d.per_eta)
  have hxzero : marginal 1 ux = 0 := tangent_zero_marginal_partialX 1 u (su.of_le (by simp)) hzero
  have point (x : ℝ) (hx' : x ∈ Icc (0 : ℝ) 1) :
      g₀ * ((∫ y in (0 : ℝ)..1, (ux (x,y))^2) + ∫ y in (0 : ℝ)..1, (uy (x,y))^2) ≤
        ∫ y in (0 : ℝ)..1, E (x,y) + B (x,y) * u (x,y) := by
    let ξ := fun y : ℝ => (x,y)
    have cξ : Continuous ξ := continuous_const.prodMk continuous_id
    have huPeriod : u (x,1) = u (x,0) := by simpa only [zero_add] using pu.2 x 0
    have hCPeriod : C (x,1) = C (x,0) := by simpa only [hy, zero_add] using pC.2 x 0
    have hq : (∫ y in (0 : ℝ)..1, π (x,y)) = 1 ∧
        (∫ y in (0 : ℝ)..1, π (x,y) * d.w (x,y)) = 1 := by
      have h := tangent_physical_fibre_normalization d.p d.V d.sp.continuous d.sV.continuous d.pp d.pV x
      simpa only [π, TorusLSVData.q, TorusLSVData.w, TorusLSVData.M, TorusLSVData.r,
        classicalConditionalMoment, hy] using h.2.2
    have hmz : ∫ y in (0 : ℝ)..1, ux (x,y) = 0 := by
      have hh := congrFun hxzero x
      change (∫ y in Icc (0 : ℝ) 1, ux (x,y)) = (0 : ℝ) at hh
      simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc] using hh
    have eD : (∫ y in (0 : ℝ)..1, d.w (x,y) * ux (x,y)) = D x := by
      simp only [D, ux, marginal, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    have hsign := tangent_normalized_fibre_principal_signed (π ∘ ξ) (d.w ∘ ξ) d.eta (d.rho ∘ ξ)
      (u ∘ ξ) (ux ∘ ξ) (uy ∘ ξ) (partialY C ∘ ξ) (d.a x) ρmax
      (sπ.continuous.comp cξ) (d.smooth_w.continuous.comp cξ) d.seta.continuous (d.srho.continuous.comp cξ)
      (sx.continuous.comp cξ) (sy.continuous.comp cξ) (cCy.comp cξ)
      (fun y => pπ (x,y)) (fun y => d.w_pos (x,y)) hq.1 hq.2 (ha₀.le.trans (ha x hx'))
      (fun y => hρ (x,y)) (fun y _ => smooth_slice_derivative_y C sC x y)
      (fun y _ => smooth_slice_derivative_y u su x y) hCPeriod huPeriod
    have hgrad := tangent_normalized_fibre_gradients (π ∘ ξ) (d.w ∘ ξ) d.eta (ux ∘ ξ) (uy ∘ ξ)
      P m₀ η₀ (sπ.continuous.comp cξ) (d.smooth_w.continuous.comp cξ) d.seta.continuous
      (sx.continuous.comp cξ) (sy.continuous.comp cξ) (fun y => pπ (x,y)) (fun y => d.w_pos (x,y))
      (fun y hy' => hπ (x,y) ⟨hx',hy'⟩) hP.le hm₀ hη₀.le (fun y hy' => hm (x,y) ⟨hx',hy'⟩)
      hη hq.1 hq.2 hmz
    dsimp only [Function.comp_apply, ξ] at hsign hgrad
    rw [eD] at hsign hgrad
    let V := ∫ y in (0 : ℝ)..1, π (x,y) * (d.w (x,y) * (ux (x,y) / π (x,y) - D x)^2)
    have hV : 0 ≤ V := intervalIntegral.integral_nonneg_of_forall zero_le_one fun y =>
      mul_nonneg (pπ (x,y)).le (mul_nonneg (d.w_pos _).le (sq_nonneg _))
    have hQ (v : ℝ → ℝ) : 0 ≤ ∫ y in (0 : ℝ)..1, (v y)^2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    have hgradX := hgrad.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hJ x hx') hP.le) hV)
    have hbound := tangent_appendix_gradient_budget (sub_pos.mpr hρmax).le hP hJ₀ ha₀.le (ha x hx')
      (hQ fun y => ux (x,y)) (hQ fun y => uy (x,y)) hV hgradX hgrad.2.1
    refine hbound.trans (hsign.trans_eq ?_)
    have eE : (∫ y in (0 : ℝ)..1,
        π (x,y) * tangentPrincipalDensity (d.a x) (d.w ∘ ξ) d.eta (d.rho ∘ ξ)
          (fun y => ux (x,y) / π (x,y)) (fun y => uy (x,y) / π (x,y)) (D x) y) =
        ∫ y in (0 : ℝ)..1, E (x,y) := by
      apply intervalIntegral.integral_congr
      intro y _
      symm
      exact tangent_weighted_principal_current_eq (π ∘ ξ) (d.w ∘ ξ) d.eta (d.rho ∘ ξ)
        (d.a x) (D x) (ux (x,y)) (uy (x,y)) y (pπ (x,y)).ne'
    have ie : IntervalIntegrable (fun y => E (x,y)) volume 0 1 := (cE.comp cξ).intervalIntegrable _ _
    have ib : IntervalIntegrable (fun y => B (x,y) * u (x,y)) volume 0 1 :=
      ((cB.mul su.continuous).comp cξ).intervalIntegrable _ _
    rw [eE, intervalIntegral.integral_add ie ib, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro y _
    change D x * (partialY C (x,y) * u (x,y)) = (partialY C (x,y) * D x) * u (x,y)
    ring
  have hb := tangent_integrate_fibre_coercivity u ux uy (fun z => E z + B z * u z) g₀ 0
    su.continuous sx.continuous sy.continuous (cE.add (cB.mul su.continuous))
    (fun x hx => by simpa only [zero_mul, add_zero] using point x hx)
  have ie : Integrable E (rectangleMeasure 1 1) := continuous_rect_integrable 1 1 (fun x y => E (x,y)) cE
  have ib : Integrable (fun z => B z * u z) (rectangleMeasure 1 1) :=
    continuous_rect_integrable 1 1 (fun x y => B (x,y) * u (x,y)) (cB.mul su.continuous)
  rw [zero_mul, add_zero, integral_add ie ib] at hb
  have mB := rectangle_continuous_memLp_two 1 1 B cB
  have mu := rectangle_continuous_memLp_two 1 1 u su.continuous
  have bx := lpNorm_tangentFibreOperator_le (partialY C) d.w ux M M₀ cCy d.smooth_w.continuous sx.continuous hM hM₀
  have bcorr : (∫ z, B z * u z ∂ν) ≤ M₀ * M * (lpNorm u 2 ν * lpNorm ux 2 ν) := calc
    _ ≤ _ := le_abs_self _
    _ ≤ _ := tangent_abs_integral_product_le mB mu
    _ ≤ (M * M₀ * lpNorm ux 2 ν) * lpNorm u 2 ν := mul_le_mul_of_nonneg_right bx lpNorm_nonneg
    _ = _ := by ring
  rw [← lpNorm_two_sq_eq ux (rectangle_continuous_memLp_two 1 1 ux sx.continuous),
    ← lpNorm_two_sq_eq uy (rectangle_continuous_memLp_two 1 1 uy sy.continuous)] at hb
  have eX : tangentPrincipalPriceCurrent d u = X :=
    funext fun z => tangent_principal_price_as_weighted d hy u su hzero z
  rw [eX]
  refine ⟨?_, hb.trans (add_le_add le_rfl bcorr)⟩
  dsimp only [g₀, tangentAppendixGradientCoefficient]
  exact mul_pos (div_pos (sub_pos.mpr hρmax) (by positivity))
    (lt_min (div_pos (mul_pos ha₀ hm₀) hJ₀) (by positivity))

private noncomputable abbrev unitMeasure := rectangleMeasure 1 1

private noncomputable def differentiate {k : ℕ} (a : PeriodicDerivativeIndex k) :=
  mixedPartial (a.val.1.val, a.val.2.val)

/-- The state norm in Appendix A, given by the square sum of the spatial
mixed derivatives through order `k`. -/
noncomputable def tangentAppendixStateNorm (k : ℕ) (u : ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ a : PeriodicDerivativeIndex k, (lpNorm (differentiate a u) 2 unitMeasure)^2)

/-- The gradient norm in Appendix A. Both derivative directions are
included for each multiindex through order `k`. -/
noncomputable def tangentAppendixGradientNorm (k : ℕ) (u : ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ a : PeriodicDerivativeIndex k,
    ((lpNorm (partialX (differentiate a u)) 2 unitMeasure)^2 +
      (lpNorm (partialY (differentiate a u)) 2 unitMeasure)^2))

/-- A mixed derivative of a smooth periodic field retains the two periods. -/
theorem mixedPartial_periodicXY {Lx Ly : ℝ} (u : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u Lx Ly) (m n : ℕ) :
    PeriodicXY (mixedPartial (m,n) u) Lx Ly := by
  have py : PeriodicXY (repeatedPartialY n u) Lx Ly := by
    induction n with
    | zero => exact pu
    | succ n ih => exact periodicXY_partialY _ Lx Ly (repeatedPartialY_smooth n u su) ih
  let v := repeatedPartialY n u
  have sv : ContDiff ℝ ∞ v := repeatedPartialY_smooth n u su
  change PeriodicXY (repeatedPartialX m v) Lx Ly
  induction m with
  | zero => exact py
  | succ m ih => exact periodicXY_partialX _ Lx Ly (repeatedPartialX_smooth m v sv) ih

set_option maxHeartbeats 1300000 in
/-- Summing the tested principal currents over the mixed derivatives
preserves the full dissipation coefficient. The product in the mixed
correction is bounded by the quadratic norms of the state and gradient. -/
theorem tangent_appendix_principal_torus_sum (d : TorusLSVData) (hy : d.Ly = 1)
    (ρmax a₀ m₀ η₀ P J₀ M₀ M : ℝ) (hρmax : ρmax < 1)
    (hρ : ∀ z, |d.rho z| ≤ ρmax)
    (ha₀ : 0 < a₀) (hm₀ : 0 < m₀) (hη₀ : 0 < η₀) (hP : 0 < P) (hJ₀ : 0 < J₀)
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ d.a x)
    (hη : ∀ y ∈ Icc (0 : ℝ) 1, η₀ ≤ d.eta y)
    (hm : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, m₀ ≤ d.w z)
    (hπ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, d.p z / d.q z.1 ≤ P)
    (hJ : ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, (d.p (x,y) / d.q x) * (d.w (x,y))⁻¹) ≤ J₀)
    (hM₀ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |d.w z| ≤ M₀)
    (hM : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |partialY (fun z => d.rho z * Real.sqrt (d.aw z) * d.eta z.2) z| ≤ M)
    (k : ℕ) (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u 1 1)
    (hzero : marginal 1 u = 0) :
    let π := fun z : ℝ × ℝ => d.p z / d.q z.1
    let g₀ := tangentAppendixGradientCoefficient (1 - ρmax) P a₀ m₀ J₀ η₀
    let ν := rectangleMeasure 1 1
    0 < g₀ ∧
      g₀ * tangentAppendixGradientNorm k u ^ 2 ≤
        (∑ a : PeriodicDerivativeIndex k,
          ∫ z, (π z)⁻¹ * partialX (differentiate a u) z * tangentPrincipalPriceCurrent d (differentiate a u) z +
            (π z)⁻¹ * partialY (differentiate a u) z * tangentPrincipalFactorCurrent d (differentiate a u) z ∂ν) +
          M₀ * M * (tangentAppendixStateNorm k u * tangentAppendixGradientNorm k u) := by
  intro π g₀ ν
  let v (a : PeriodicDerivativeIndex k) := differentiate a u
  let A (a : PeriodicDerivativeIndex k) := lpNorm (v a) 2 ν
  let X (a : PeriodicDerivativeIndex k) := lpNorm (partialX (v a)) 2 ν
  let Y (a : PeriodicDerivativeIndex k) := lpNorm (partialY (v a)) 2 ν
  let D (a : PeriodicDerivativeIndex k) := Real.sqrt (X a ^ 2 + Y a ^ 2)
  let energy (a : PeriodicDerivativeIndex k) :=
    ∫ z, (π z)⁻¹ * partialX (v a) z * tangentPrincipalPriceCurrent d (v a) z +
      (π z)⁻¹ * partialY (v a) z * tangentPrincipalFactorCurrent d (v a) z ∂ν
  have hprincipal := tangent_appendix_principal_torus d hy ρmax a₀ m₀ η₀ P J₀ M₀ M
    hρmax hρ ha₀ hm₀ hη₀ hP hJ₀ ha hη hm hπ hJ hM₀ hM
  have hMx : 0 ≤ M₀ ∧ 0 ≤ M := by
    have h : (0,0) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩
    exact ⟨(abs_nonneg _).trans (hM₀ _ h), (abs_nonneg _).trans (hM _ h)⟩
  have hMprod := mul_nonneg hMx.1 hMx.2
  have hD (a : PeriodicDerivativeIndex k) : D a ^ 2 = X a ^ 2 + Y a ^ 2 :=
    Real.sq_sqrt (by positivity)
  have step (a : PeriodicDerivativeIndex k) : g₀ * D a ^ 2 ≤ energy a + M₀ * M * (A a * D a) := by
    have se : ContDiff ℝ ∞ (v a) := mixedPartial_smooth _ _ su
    have pe : PeriodicXY (v a) 1 1 := mixedPartial_periodicXY u su pu _ _
    have he : marginal 1 (v a) = 0 := tangent_mixedPartial_zero_marginal 1 1 zero_le_one u su pu hzero _
    have hX : X a ≤ D a := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hA : 0 ≤ A a := lpNorm_nonneg
    rw [hD]
    exact (hprincipal (v a) se pe he).2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hA) hMprod))
  have eD : Real.sqrt (∑ a, D a ^ 2) = tangentAppendixGradientNorm k u := by
    unfold tangentAppendixGradientNorm
    congr 1
    exact Finset.sum_congr rfl fun a _ => hD a
  have hvec : (∑ a, A a * D a) ≤ tangentAppendixStateNorm k u * tangentAppendixGradientNorm k u := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ A D
    rwa [eD] at h
  have hnorm : tangentAppendixGradientNorm k u ^ 2 = ∑ a, D a ^ 2 := by
    rw [← eD, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg (D a))]
  refine ⟨(hprincipal u su pu hzero).1, ?_⟩
  change g₀ * tangentAppendixGradientNorm k u ^ 2 ≤ (∑ a, energy a) + _
  rw [hnorm, Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => step a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum Finset.univ (fun a => A a * D a) (M₀ * M)] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvec hMprod))

end DufetelleMath.MathematicalFinance
