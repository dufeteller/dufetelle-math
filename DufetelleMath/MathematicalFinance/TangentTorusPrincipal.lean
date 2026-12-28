/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentSpatialNorms
import DufetelleMath.MathematicalFinance.TangentFibreCoercivity

/-! Coercivity for the physical weighted principal currents. -/

open MeasureTheory Set LSV
open scoped ENNReal ContDiff

namespace DufetelleMath.MathematicalFinance

/-- The nonlocal principal form of a calibrated tangent on the physical
unit torus controls its two unweighted first derivatives. All constants
are explicit in the bounds on the reference coefficients. -/
theorem tangent_physical_principal_torus (d : TorusLSVData) (hy : d.Ly = 1)
    (ρmax a₀ m₀ η₀ P M : ℝ) (hρmax : ρmax < 1)
    (hρ : ∀ z, |d.rho z| ≤ ρmax)
    (ha₀ : 0 < a₀) (hm₀ : 0 < m₀) (hη₀ : 0 < η₀) (hP : 0 < P)
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ d.a x)
    (hη : ∀ y ∈ Icc (0 : ℝ) 1, η₀ ≤ d.eta y)
    (hm : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, m₀ ≤ d.w z)
    (hπ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, d.p z / d.q z.1 ≤ P)
    (hM : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |partialY (fun z => d.rho z * Real.sqrt (d.aw z) * d.eta z.2) z| ≤ M)
    (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u 1 1)
    (hzero : marginal 1 u = 0) :
    let π := fun z : ℝ × ℝ => d.p z / d.q z.1
    let C := fun z : ℝ × ℝ => d.rho z * Real.sqrt (d.aw z) * d.eta z.2
    let D := fun x => marginal 1 (fun z => d.w z * partialX u z) x
    let X := fun z : ℝ × ℝ => d.aw z / 2 * (partialX u z - π z * D z.1) + C z * partialY u z
    let Y := fun z : ℝ × ℝ => d.eta z.2 ^ 2 / 2 * partialY u z
    let α := 1 - ρmax
    let γ := min (α * a₀ / 4 * (m₀ / (P * m₀⁻¹))) (α / 2 * (η₀^2 / P))
    let B := m₀⁻¹ * M^2 / (α * a₀)
    let ν := rectangleMeasure 1 1
    0 < γ ∧ 0 ≤ B ∧
      γ * ((∫ z, (partialX u z)^2 ∂ν) + ∫ z, (partialY u z)^2 ∂ν) ≤
        (∫ z, (π z)⁻¹ * partialX u z * X z + (π z)⁻¹ * partialY u z * Y z ∂ν) +
          B * ∫ z, (u z)^2 ∂ν := by
  intro π C D X Y α γ B ν
  let ux := partialX u
  let uy := partialY u
  let E := fun z => (π z)⁻¹ * ux z * X z + (π z)⁻¹ * uy z * Y z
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
  have pC : PeriodicXY C d.Lx d.Ly := (d.per_rho.mul (d.per_aw.map Real.sqrt)).mul
    (periodic_liftY d.eta d.Lx d.Ly d.per_eta)
  have hxzero : marginal 1 ux = 0 := tangent_zero_marginal_partialX 1 u
    (su.of_le (by simp)) hzero
  have point (x : ℝ) (hx' : x ∈ Icc (0 : ℝ) 1) :
      γ * ((∫ y in (0 : ℝ)..1, (ux (x,y))^2) + ∫ y in (0 : ℝ)..1, (uy (x,y))^2) ≤
        (∫ y in (0 : ℝ)..1, E (x,y)) + B * ∫ y in (0 : ℝ)..1, (u (x,y))^2 := by
    let ξ := fun y : ℝ => (x,y)
    have cξ : Continuous ξ := continuous_const.prodMk continuous_id
    have huPeriod : u (x,1) = u (x,0) := by simpa only [zero_add] using pu.2 x 0
    have hCPeriod : C (x,1) = C (x,0) := by
      simpa only [hy, zero_add] using pC.2 x 0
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
    have h := tangent_normalized_fibre_coercive (π ∘ ξ) (d.w ∘ ξ) d.eta (d.rho ∘ ξ)
      (u ∘ ξ) (ux ∘ ξ) (uy ∘ ξ) (partialY C ∘ ξ)
      (d.a x) a₀ ρmax M P m₀ η₀ (sπ.continuous.comp cξ) (d.smooth_w.continuous.comp cξ)
      d.seta.continuous (d.srho.continuous.comp cξ) (su.continuous.comp cξ)
      (sx.continuous.comp cξ) (sy.continuous.comp cξ)
      ((smooth_partialY C sC).continuous.comp cξ)
      (fun y => pπ (x,y)) (fun y => d.w_pos (x,y)) (fun y hy' => hπ (x,y) ⟨hx',hy'⟩)
      hP hm₀ hη₀ (fun y hy' => hm (x,y) ⟨hx',hy'⟩) hη hq.1 hq.2 hmz ha₀ (ha x hx') hρmax
      (fun y => hρ (x,y)) (fun y _ => smooth_slice_derivative_y C sC x y)
      (fun y _ => smooth_slice_derivative_y u su x y) hCPeriod huPeriod
      (fun y hy' => hM (x,y) ⟨hx', hy'⟩)
    have hmain := h.2.2
    dsimp only [Function.comp_apply, ξ] at hmain
    rw [eD] at hmain
    refine hmain.trans (add_le_add (le_of_eq ?_) le_rfl)
    apply intervalIntegral.integral_congr
    intro y _
    symm
    exact tangent_weighted_principal_current_eq (π ∘ ξ) (d.w ∘ ξ) d.eta (d.rho ∘ ξ)
      (d.a x) (D x) (ux (x,y)) (uy (x,y)) y (pπ (x,y)).ne'
  have hα : 0 < α := sub_pos.mpr hρmax
  refine ⟨lt_min (by positivity) (by positivity), by dsimp only [B]; positivity, ?_⟩
  exact tangent_integrate_fibre_coercivity u ux uy E γ B su.continuous sx.continuous sy.continuous cE point

end DufetelleMath.MathematicalFinance
