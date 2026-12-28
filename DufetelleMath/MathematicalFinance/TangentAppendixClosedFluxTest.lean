/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixClosedPrincipal

/-! Weighted full-current pairing before taking divergence on the closed higher graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped InnerProductSpace ContDiff

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev X := PeriodicRectangleL2 1 1
private noncomputable abbrev H (k : ℕ) := periodicSobolevHn 1 1 k
private abbrev unitCell := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

private theorem smooth_inverseFibreDensity (d : TorusLSVData) : ContDiff ℝ ∞ (tangentInverseFibreDensity d) :=
  (d.smooth_q.comp contDiff_fst).div d.sp fun z => (d.pp z).ne'

/-- The clamped representative of the first derivative of the inverse
conditional density. The index zero is the price derivative. -/
noncomputable def tangentAppendixClosedWeightDerivative (d : TorusLSVData) (i : Fin 2) :
    BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  if i = 0 then
    unitRectangleExtension
      ⟨fun z : ↥unitCell => partialX (tangentInverseFibreDensity d) z.val,
        (smooth_partialX _ (smooth_inverseFibreDensity d)).continuous.comp continuous_subtype_val⟩
  else
    unitRectangleExtension
      ⟨fun z : ↥unitCell => partialY (tangentInverseFibreDensity d) z.val,
        (smooth_partialY _ (smooth_inverseFibreDensity d)).continuous.comp continuous_subtype_val⟩

/-- The clamped weight derivative agrees with the derivative on the
closed cell. -/
theorem tangentAppendixClosedWeightDerivative_apply (d : TorusLSVData) (i : Fin 2) (z : ℝ × ℝ)
    (hz : z ∈ unitCell) : tangentAppendixClosedWeightDerivative d i z =
      if i = 0 then partialX (tangentInverseFibreDensity d) z else partialY (tangentInverseFibreDensity d) z := by
  by_cases hi : i = 0
  · simp only [tangentAppendixClosedWeightDerivative, hi, ite_true]
    exact unitRectangleExtension_apply _ z hz
  · simp only [tangentAppendixClosedWeightDerivative, hi, ite_false]
    exact unitRectangleExtension_apply _ z hz

/-- The weighted full-current tests on the closed graph, expressed in the
L² coordinates of the gradient of each weighted state derivative. -/
noncomputable def tangentAppendixClosedFullFluxTest (d : TorusLSVData) (s : ℕ)
    (M : Fin 6 → H (s+2) →L[ℝ] H (s+2)) (u : H (s+2)) : ℝ :=
  let k := s+1
  let w := tangentAppendixClosedWeight d
  let wx := tangentAppendixClosedWeightDerivative d 0
  let wy := tangentAppendixClosedWeightDerivative d 1
  let U := periodicSobolevHnRestrict 1 1 (Nat.le_succ k) u
  let Dx := periodicSobolevHnDx 1 1 k u
  let Dy := periodicSobolevHnDy 1 1 k u
  let F := tangentHigherCurrentsFromMultipliers s M u
  ∑ a : PeriodicDerivativeIndex k,
    (⟪Analysis.lpBoundedMultiplier wx (U.val a) + Analysis.lpBoundedMultiplier w (Dx.val a), F.1.val a⟫_ℝ +
      ⟪Analysis.lpBoundedMultiplier wy (U.val a) + Analysis.lpBoundedMultiplier w (Dy.val a), F.2.val a⟫_ℝ)

/-- The full-current weighted test is continuous in the higher state graph. -/
theorem continuous_tangentAppendixClosedFullFluxTest (d : TorusLSVData) (s : ℕ)
    (M : Fin 6 → H (s+2) →L[ℝ] H (s+2)) : Continuous (tangentAppendixClosedFullFluxTest d s M) := by
  let k := s+1
  let w : X →L[ℝ] X := Analysis.lpBoundedMultiplier (tangentAppendixClosedWeight d)
  let wx : X →L[ℝ] X := Analysis.lpBoundedMultiplier (tangentAppendixClosedWeightDerivative d 0)
  let wy : X →L[ℝ] X := Analysis.lpBoundedMultiplier (tangentAppendixClosedWeightDerivative d 1)
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ k)
  let F := tangentHigherCurrentsFromMultipliers s M
  have cEval (a : PeriodicDerivativeIndex k) : Continuous (fun u : H k => u.val a) :=
    (continuous_apply a).comp continuous_subtype_val
  exact continuous_finsetSum _ fun a _ =>
    (((wx.continuous.comp ((cEval a).comp R.continuous)).add
      (w.continuous.comp ((cEval a).comp (periodicSobolevHnDx 1 1 k).continuous))).inner
      ((cEval a).comp F.continuous.fst)).add
      (((wy.continuous.comp ((cEval a).comp R.continuous)).add
        (w.continuous.comp ((cEval a).comp (periodicSobolevHnDy 1 1 k).continuous))).inner
        ((cEval a).comp F.continuous.snd))

private noncomputable abbrev μ := (cellMeasure 1).prod (cellMeasure 1)

/-- The derivative of the weighted state is represented by the two
bounded multiplier terms in each spatial direction. -/
theorem tangentAppendixClosedWeightedDerivative_ae (d : TorusLSVData) (i : Fin 2)
    (u du : X) (v e : ℝ × ℝ → ℝ) (hu : u =ᵐ[μ] v) (hdu : du =ᵐ[μ] e) :
    (Analysis.lpBoundedMultiplier (tangentAppendixClosedWeightDerivative d i) u +
      Analysis.lpBoundedMultiplier (tangentAppendixClosedWeight d) du : X) =ᵐ[μ]
      fun z => (if i = 0 then partialX (tangentInverseFibreDensity d) z else partialY (tangentInverseFibreDensity d) z) *
        v z + tangentInverseFibreDensity d z * e z := by
  let w := tangentAppendixClosedWeight d
  let wi := tangentAppendixClosedWeightDerivative d i
  let M := Analysis.lpBoundedMultiplier wi u
  let N := Analysis.lpBoundedMultiplier w du
  have support := rectangleMeasure_ae_mem 1 1
  rw [show rectangleMeasure 1 1 = μ by simp [μ,rectangleMeasure,cellMeasure]] at support
  filter_upwards [Lp.coeFn_add M N, Analysis.lpBoundedMultiplier_coe wi u,
    Analysis.lpBoundedMultiplier_coe w du, tangentAppendixClosedWeight_ae d, support, hu, hdu] with z h hM hN hW hz hv he
  rw [h, Pi.add_apply, hM, hN, hW, hv, he]
  exact congrArg (fun r => r * v z + tangentInverseFibreDensity d z * e z)
    (tangentAppendixClosedWeightDerivative_apply d i z hz)

set_option maxHeartbeats 1300000 in
/-- The closed full-current pairing agrees with the physical smooth pairing
whenever the higher current jets are the two physical smooth jets. -/
theorem tangentAppendixClosedFullFluxTest_on_smooth (d : TorusLSVData) (s : ℕ)
    (M : Fin 6 → H (s+2) →L[ℝ] H (s+2)) (u x y : smoothPeriodicFunctions 1 1)
    (hx : x.val = tangentPriceCurrent d u.val) (hy : y.val = tangentFactorCurrent d u.val)
    (hF : tangentHigherCurrentsFromMultipliers s M (smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) u) =
      (smoothPeriodicHigherSobolevLinearMap 1 1 (s+1) x, smoothPeriodicHigherSobolevLinearMap 1 1 (s+1) y)) :
    tangentAppendixClosedFullFluxTest d s M (smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) u) =
      tangentAppendixFullFluxTestSum d (s+1) (tangentInverseFibreDensity d) u.val := by
  let k := s+1
  let w := tangentInverseFibreDensity d
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) u
  let jₖ := smoothPeriodicHigherSobolevLinearMap 1 1 k
  let ux : smoothPeriodicFunctions 1 1 :=
    ⟨partialX u.val, smooth_partialX _ u.prop.1, periodicXY_partialX _ 1 1 u.prop.1 u.prop.2⟩
  let uy : smoothPeriodicFunctions 1 1 :=
    ⟨partialY u.val, smooth_partialY _ u.prop.1, periodicXY_partialY _ 1 1 u.prop.1 u.prop.2⟩
  have heX : periodicSobolevHnDx 1 1 k j = jₖ ux := periodicSobolevHnDx_on_smooth 1 1 k u
  have heY : periodicSobolevHnDy 1 1 k j = jₖ uy := periodicSobolevHnDy_on_smooth 1 1 k u
  have heR : periodicSobolevHnRestrict 1 1 (Nat.le_succ k) j = jₖ u :=
    periodicSobolevHnRestrict_on_smooth 1 1 (Nat.le_succ k) u
  unfold tangentAppendixClosedFullFluxTest tangentAppendixFullFluxTestSum
  dsimp only [j, jₖ, k] at heX heY heR
  simp only [heX, heY, heR, hF]
  refine Finset.sum_congr rfl fun a _ => ?_
  let m := a.val.1.val
  let n := a.val.2.val
  let v := mixedPartial (m,n) u.val
  let g := fun z => w z * v z
  have sv : ContDiff ℝ ∞ v := mixedPartial_smooth _ _ u.prop.1
  have sw : ContDiff ℝ ∞ w := smooth_inverseFibreDensity d
  have hu : (jₖ u).val a =ᵐ[μ] v := smoothPeriodicHigherSobolevJet_coe 1 1 k u a
  have hux : (jₖ ux).val a =ᵐ[μ] partialX v := (smoothPeriodicHigherSobolevJet_coe 1 1 k ux a).trans
    (ae_of_all _ (congrFun (mixedPartial_partialX _ u.prop.1 m n)))
  have huy : (jₖ uy).val a =ᵐ[μ] partialY v := (smoothPeriodicHigherSobolevJet_coe 1 1 k uy a).trans
    (ae_of_all _ (congrFun (mixedPartial_partialY _ u.prop.1 m n)))
  have aX : (jₖ x).val a =ᵐ[μ] mixedPartial (m,n) x.val :=
    smoothPeriodicHigherSobolevJet_coe 1 1 k x a
  have aY : (jₖ y).val a =ᵐ[μ] mixedPartial (m,n) y.val :=
    smoothPeriodicHigherSobolevJet_coe 1 1 k y a
  have hX := tangentAppendixClosedWeightedDerivative_ae d 0 _ _ v (partialX v) hu hux
  have hY := tangentAppendixClosedWeightedDerivative_ae d 1 _ _ v (partialY v) hu huy
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [L2.inner_def]
    change _ = ∫ z, partialX g z * mixedPartial (m,n) (tangentPriceCurrent d u.val) z ∂rectangleMeasure 1 1
    rw [show rectangleMeasure 1 1 = μ by simp [μ,rectangleMeasure,cellMeasure]]
    apply integral_congr_ae
    rw [hx] at aX
    filter_upwards [hX, aX] with z h₁ h₂
    rw [Real.inner_apply,h₁,h₂,partialX_smooth_mul w v sw sv]
    rfl
  · rw [L2.inner_def]
    change _ = ∫ z, partialY g z * mixedPartial (m,n) (tangentFactorCurrent d u.val) z ∂rectangleMeasure 1 1
    rw [show rectangleMeasure 1 1 = μ by simp [μ,rectangleMeasure,cellMeasure]]
    apply integral_congr_ae
    rw [hy] at aY
    filter_upwards [hY, aY] with z h₁ h₂
    rw [Real.inner_apply,h₁,h₂,partialY_smooth_mul w v sw sv]
    split
    · rename_i h
      exact ((show (1 : Fin 2) ≠ 0 by decide) h).elim
    · rfl

set_option maxHeartbeats 1300000 in
/-- The Appendix A flux error bound for the actual closed physical currents
on the higher spatial graph with zero price marginal. -/
theorem tangent_appendix_closed_flux_error_le (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (s : ℕ) (u : H (s+2)) (hzero : periodicHigherFibreProjection (s+2) u = 0)
    (W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ᵐ z ∂rectangleMeasure 1 1, |tangentInverseFibreDensity d z| ≤ W)
    (hwx : ∀ᵐ z ∂rectangleMeasure 1 1, |partialX (tangentInverseFibreDensity d) z| ≤ W)
    (hwy : ∀ᵐ z ∂rectangleMeasure 1 1, |partialY (tangentInverseFibreDensity d) z| ≤ W)
    (B : Fin 9 → ℕ → ℕ → ℝ)
    (hB : ∀ l i j, i + j ≤ s+1 → ∀ z ∈ unitCell,
      |mixedPartial (i,j) (fun w => tangentCurrentCoefficientVector d w l) z| ≤ B l i j) :
    let k := s+1
    let A := tangentAppendixClosedStateNorm k (periodicSobolevHnRestrict 1 1 (Nat.le_succ k) u)
    let D := tangentAppendixClosedGradientNorm k u
    let P₀ := periodicPhysicalPrincipalFluxBound d
    let Rₖ := tangentPhysicalFluxRemainderBudget k B
    |tangentAppendixClosedFullFluxTest d s (tangentHigherPhysicalMultipliers (s+2) d hx hy) u -
      tangentAppendixClosedPrincipalTest d k u| ≤ W * A * (2 * P₀ * D + Rₖ * A) + W * Rₖ * A * D := by
  intro k A D P₀ Rₖ
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ k)
  let α := fun v => tangentAppendixClosedStateNorm k (R v)
  let δ := tangentAppendixClosedGradientNorm k
  let M := tangentHigherPhysicalMultipliers (s+2) d hx hy
  let F := tangentAppendixClosedFullFluxTest d s M
  let E := tangentAppendixClosedPrincipalTest d k
  have cA : Continuous α := (continuous_tangentAppendixClosedStateNorm k).comp R.continuous
  have cD : Continuous δ := continuous_tangentAppendixClosedGradientNorm k
  have cF : Continuous F := continuous_tangentAppendixClosedFullFluxTest d s M
  have cE : Continuous E := continuous_tangentAppendixClosedPrincipalTest d k
  have cl : IsClosed {v | |F v - E v| ≤
      W * α v * (2 * P₀ * δ v + Rₖ * α v) + W * Rₖ * α v * δ v} :=
    isClosed_le (continuous_abs.comp (cF.sub cE))
      (((continuous_const.mul cA).mul ((continuous_const.mul cD).add (continuous_const.mul cA))).add
        ((continuous_const.mul cA).mul cD))
  refine periodicHigherZeroMarginal_induction (k+1) _ cl ?_ u hzero
  intro v hv
  obtain ⟨x, y, hX, hY, hF⟩ :=
    tangentHigherCurrentsFromMultipliers_physical_on_smooth s d hx hy M
      (fun i f => periodicUnitSobolevMultiplier_on_smooth (s+2) (tangentHigherSmoothCoefficients d hx hy i) f) v
  have hfull : F (smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) v) =
      tangentAppendixFullFluxTestSum d k (tangentInverseFibreDensity d) v.val :=
    tangentAppendixClosedFullFluxTest_on_smooth d s M v x y hX hY hF
  have hprincipal := tangentAppendixClosedPrincipalTest_on_smooth d hy k v hv
  let w := tangentInverseFibreDensity d
  have sw : ContDiff ℝ ∞ w := smooth_inverseFibreDensity d
  change |F _ - E _| ≤ W * α _ * (2 * P₀ * δ _ + Rₖ * α _) + W * Rₖ * α _ * δ _
  rw [hfull]
  simp only [E, α, δ, R, hprincipal, periodicSobolevHnRestrict_on_smooth,
    tangentAppendixClosedStateNorm_on_smooth, tangentAppendixClosedGradientNorm_on_smooth]
  rw [tangentAppendixFullFluxTestSum_eq d hx hy k v w sw, add_sub_cancel_left]
  exact abs_tangentAppendixTestFluxErrorSum_le d hx hy k v hv w sw W hW hw hwx hwy B hB

end DufetelleMath.MathematicalFinance
