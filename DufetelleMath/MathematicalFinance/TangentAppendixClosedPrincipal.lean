/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixClosedEnergy

/-! The quantitative principal energy on the closed higher Sobolev graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped InnerProductSpace ContDiff

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev X := PeriodicRectangleL2 1 1
private noncomputable abbrev μ := (cellMeasure 1).prod (cellMeasure 1)

private noncomputable def gradientPair (k : ℕ) (u : periodicSobolevHn 1 1 (k+1)) (a : PeriodicDerivativeIndex k) : X × X :=
  ((periodicSobolevHnDx 1 1 k u).val a, (periodicSobolevHnDy 1 1 k u).val a)

/-- The diagonal principal pairing on the closed higher Sobolev graph.
Each term uses the physical bounded principal flux on an L² gradient pair. -/
noncomputable def tangentAppendixClosedPrincipalTest (d : TorusLSVData) (k : ℕ)
    (u : periodicSobolevHn 1 1 (k+1)) : ℝ :=
  ∑ a : PeriodicDerivativeIndex k,
    let v := gradientPair k u a
    let F := periodicPhysicalPrincipalFlux d v
    let w := tangentAppendixClosedWeight d
    ⟪Analysis.lpBoundedMultiplier w v.1, F.1⟫_ℝ +
      ⟪Analysis.lpBoundedMultiplier w v.2, F.2⟫_ℝ

/-- The closed principal pairing is continuous in the higher graph. -/
theorem continuous_tangentAppendixClosedPrincipalTest (d : TorusLSVData) (k : ℕ) :
    Continuous (tangentAppendixClosedPrincipalTest d k) := by
  let w := tangentAppendixClosedWeight d
  let P := periodicPhysicalPrincipalFlux d
  let M : X →L[ℝ] X := Analysis.lpBoundedMultiplier w
  have grad (a : PeriodicDerivativeIndex k) : Continuous (fun u => gradientPair k u a) := by
    have cEval : Continuous (fun u : periodicSobolevHn 1 1 k => u.val a) :=
      (continuous_apply a).comp continuous_subtype_val
    exact (cEval.comp (periodicSobolevHnDx 1 1 k).continuous).prodMk
      (cEval.comp (periodicSobolevHnDy 1 1 k).continuous)
  exact continuous_finsetSum _ fun a _ =>
    ((M.continuous.comp (grad a).fst).inner (P.continuous.comp (grad a)).fst).add
      ((M.continuous.comp (grad a).snd).inner (P.continuous.comp (grad a)).snd)

private theorem closedPrincipal_pairing (d : TorusLSVData) (u q : X) (v f : ℝ × ℝ → ℝ)
    (hv : u =ᵐ[μ] v) (hf : q =ᵐ[μ] f) :
    ⟪Analysis.lpBoundedMultiplier (tangentAppendixClosedWeight d) u, q⟫_ℝ =
      ∫ z, tangentInverseFibreDensity d z * v z * f z ∂rectangleMeasure 1 1 := by
  rw [L2.inner_def, show rectangleMeasure 1 1 = μ by simp [μ,rectangleMeasure,cellMeasure]]
  apply integral_congr_ae
  filter_upwards [Analysis.lpBoundedMultiplier_coe (tangentAppendixClosedWeight d) u,
    tangentAppendixClosedWeight_ae d, hv, hf] with z h hW hV hF
  rw [Real.inner_apply,h,hW,hV,hF]

set_option maxHeartbeats 1300000 in
/-- On the smooth zero-marginal core the closed pairing is the standard
physical principal flux pairing in the weighted energy. -/
theorem tangentAppendixClosedPrincipalTest_on_smooth (d : TorusLSVData) (hy : d.Ly = 1) (k : ℕ)
    (u : smoothPeriodicFunctions 1 1) (hu : marginal 1 u.val = 0) :
    tangentAppendixClosedPrincipalTest d k (smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) u) =
      tangentAppendixPrincipalTestSum d k (tangentInverseFibreDensity d) u.val := by
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) u
  let ux : smoothPeriodicFunctions 1 1 :=
    ⟨partialX u.val, smooth_partialX _ u.prop.1, periodicXY_partialX _ 1 1 u.prop.1 u.prop.2⟩
  let uy : smoothPeriodicFunctions 1 1 :=
    ⟨partialY u.val, smooth_partialY _ u.prop.1, periodicXY_partialY _ 1 1 u.prop.1 u.prop.2⟩
  have heX : periodicSobolevHnDx 1 1 k j = smoothPeriodicHigherSobolevLinearMap 1 1 k ux :=
    periodicSobolevHnDx_on_smooth 1 1 k u
  have heY : periodicSobolevHnDy 1 1 k j = smoothPeriodicHigherSobolevLinearMap 1 1 k uy :=
    periodicSobolevHnDy_on_smooth 1 1 k u
  unfold tangentAppendixClosedPrincipalTest tangentAppendixPrincipalTestSum
  refine Finset.sum_congr rfl fun a _ => ?_
  let m := a.val.1.val
  let n := a.val.2.val
  let v := mixedPartial (m,n) u.val
  let q := gradientPair k j a
  let F := periodicPhysicalPrincipalFlux d q
  have sv : ContDiff ℝ ∞ v := mixedPartial_smooth _ _ u.prop.1
  have pv : PeriodicXY v 1 1 := mixedPartial_periodicXY _ u.prop.1 u.prop.2 m n
  have zv : marginal 1 v = 0 := tangent_mixedPartial_zero_marginal 1 1 zero_le_one _ u.prop.1 u.prop.2 hu _
  let J := smoothPeriodicSobolevTest v sv pv
  have hX : q.1 =ᵐ[μ] partialX v := by
    change (periodicSobolevHnDx 1 1 k j).val a =ᵐ[μ] partialX v
    rw [heX]
    exact (smoothPeriodicHigherSobolevJet_coe 1 1 k ux a).trans
      (ae_of_all _ (congrFun (mixedPartial_partialX _ u.prop.1 m n)))
  have hY : q.2 =ᵐ[μ] partialY v := by
    change (periodicSobolevHnDy 1 1 k j).val a =ᵐ[μ] partialY v
    rw [heY]
    exact (smoothPeriodicHigherSobolevJet_coe 1 1 k uy a).trans
      (ae_of_all _ (congrFun (mixedPartial_partialY _ u.prop.1 m n)))
  have jX : J.val.2.1 =ᵐ[μ] partialX v :=
    (continuous_memLp_periodicRectangle 1 1 (smooth_partialX _ sv).continuous).coeFn_toLp
  have jY : J.val.2.2 =ᵐ[μ] partialY v :=
    (continuous_memLp_periodicRectangle 1 1 (smooth_partialY _ sv).continuous).coeFn_toLp
  have eq : q = (J.val.2.1,J.val.2.2) := Prod.ext (Lp.ext (hX.trans jX.symm)) (Lp.ext (hY.trans jY.symm))
  have he := periodicPhysicalPrincipalFlux_on_smooth_zero_marginal d hy v sv pv zv
  have fX : F.1 =ᵐ[μ] tangentPrincipalPriceCurrent d v := by
    change (periodicPhysicalPrincipalFlux d q).1 =ᵐ[μ] _
    rw [eq]
    exact he.1
  have fY : F.2 =ᵐ[μ] tangentPrincipalFactorCurrent d v := by
    change (periodicPhysicalPrincipalFlux d q).2 =ᵐ[μ] _
    rw [eq]
    exact he.2
  change ⟪_, F.1⟫_ℝ + ⟪_, F.2⟫_ℝ = _
  rw [closedPrincipal_pairing d _ _ _ _ hX fX, closedPrincipal_pairing d _ _ _ _ hY fY]
  have hx : Integrable (fun z => tangentInverseFibreDensity d z * partialX v z * tangentPrincipalPriceCurrent d v z)
      (rectangleMeasure 1 1) := by
    rw [show rectangleMeasure 1 1 = μ by simp [μ,rectangleMeasure,cellMeasure]]
    have h := (Lp.memLp (Analysis.lpBoundedMultiplier (tangentAppendixClosedWeight d) q.1)).integrable_mul (Lp.memLp F.1)
    refine h.congr ?_
    filter_upwards [Analysis.lpBoundedMultiplier_coe (tangentAppendixClosedWeight d) q.1,
      tangentAppendixClosedWeight_ae d, hX, fX] with z h hW hV hF
    simp only [Pi.mul_apply]
    rw [h,hW,hV,hF]
  have hy' : Integrable (fun z => tangentInverseFibreDensity d z * partialY v z * tangentPrincipalFactorCurrent d v z)
      (rectangleMeasure 1 1) := by
    rw [show rectangleMeasure 1 1 = μ by simp [μ,rectangleMeasure,cellMeasure]]
    have h := (Lp.memLp (Analysis.lpBoundedMultiplier (tangentAppendixClosedWeight d) q.2)).integrable_mul (Lp.memLp F.2)
    refine h.congr ?_
    filter_upwards [Analysis.lpBoundedMultiplier_coe (tangentAppendixClosedWeight d) q.2,
      tangentAppendixClosedWeight_ae d, hY, fY] with z h hW hV hF
    simp only [Pi.mul_apply]
    rw [h,hW,hV,hF]
  exact (integral_add hx hy').symm

set_option maxHeartbeats 1300000 in
/-- The Appendix A principal spatial coercivity extends to the closed
higher graph on the zero-marginal subspace, with the same coefficient. -/
theorem tangent_appendix_closed_principal_coercivity (d : TorusLSVData) (hy : d.Ly = 1)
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
    (hM : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |partialY (tangentMixedMultiplier d) z| ≤ M)
    (k : ℕ) (u : periodicSobolevHn 1 1 (k+1)) (hzero : periodicHigherFibreProjection (k+1) u = 0) :
    let g₀ := tangentAppendixGradientCoefficient (1 - ρmax) P a₀ m₀ J₀ η₀
    let A := tangentAppendixClosedStateNorm k (periodicSobolevHnRestrict 1 1 (Nat.le_succ k) u)
    let D := tangentAppendixClosedGradientNorm k u
    0 < g₀ ∧ g₀ * D^2 ≤ tangentAppendixClosedPrincipalTest d k u + M₀ * M * (A * D) := by
  intro g₀ A D
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ k)
  let α := tangentAppendixClosedStateNorm k
  let δ := tangentAppendixClosedGradientNorm k
  let E := tangentAppendixClosedPrincipalTest d k
  have hp := tangent_appendix_principal_torus_sum d hy ρmax a₀ m₀ η₀ P J₀ M₀ M hρmax hρ
    ha₀ hm₀ hη₀ hP hJ₀ ha hη hm hπ hJ hM₀ hM k
  have h0 : 0 < g₀ := by
    dsimp only [g₀, tangentAppendixGradientCoefficient]
    exact mul_pos (div_pos (sub_pos.mpr hρmax) (by positivity))
      (lt_min (div_pos (mul_pos ha₀ hm₀) hJ₀) (by positivity))
  refine ⟨h0, ?_⟩
  change g₀ * δ u ^ 2 ≤ E u + M₀ * M * (α (R u) * δ u)
  have cA : Continuous (fun v => α (R v)) := (continuous_tangentAppendixClosedStateNorm k).comp R.continuous
  have cD : Continuous δ := continuous_tangentAppendixClosedGradientNorm k
  have cE : Continuous E := continuous_tangentAppendixClosedPrincipalTest d k
  have closed : IsClosed {v | g₀ * δ v ^ 2 ≤ E v + M₀ * M * (α (R v) * δ v)} :=
    isClosed_le (continuous_const.mul (cD.pow 2))
      (cE.add (continuous_const.mul (cA.mul cD)))
  refine periodicHigherZeroMarginal_induction (k+1) _ closed ?_ u hzero
  intro v hv
  simp only [R, α, δ, E, periodicSobolevHnRestrict_on_smooth, tangentAppendixClosedStateNorm_on_smooth,
    tangentAppendixClosedGradientNorm_on_smooth, tangentAppendixClosedPrincipalTest_on_smooth d hy k v hv]
  have H := (hp v.val v.prop.1 v.prop.2 hv).2
  have ew (z : ℝ × ℝ) : (d.p z / d.q z.1)⁻¹ = tangentInverseFibreDensity d z := inv_div _ _
  simp only [ew] at H
  exact H

end DufetelleMath.MathematicalFinance
