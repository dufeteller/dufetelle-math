/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicLocalVarianceRiskLp
import DufetelleMath.MathematicalFinance.PeriodicBochnerSobolevReconstruction

/-! The physical variance source pairs with the second-order risk density. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff ENNReal InnerProductSpace

namespace DufetelleMath.MathematicalFinance
noncomputable section

private abbrev μ := cellMeasure 1
private abbrev ν := μ.prod μ
private abbrev E := ↥(PeriodicRectangleL2 1 1)
private abbrev H := ↥(periodicSobolevHn 1 1 2)
private abbrev P := ↥(Lp ℝ 2 μ)
private abbrev Plane := ℝ × ℝ

/-- The physical derivative of the forward source in the local variance direction. -/
def tangentLocalVarianceSource (d : TorusLSVData) (h : ℝ → ℝ) (z : Plane) : ℝ :=
  let F := fun w : Plane => d.p w * d.w w * h w.1
  let G := fun w : Plane => d.p w * (tangentMixedMultiplier d w / (2*d.a w.1)) * h w.1
  (partialX (partialX F) z + partialX F z) / 2 + partialX (partialY G) z

theorem continuous_tangentLocalVarianceSource (d : TorusLSVData) {h : ℝ → ℝ} (sh : ContDiff ℝ ∞ h) :
    Continuous (tangentLocalVarianceSource d h) := by
  let F := fun w : Plane => d.p w * d.w w * h w.1
  let G := fun w : Plane => d.p w * (tangentMixedMultiplier d w / (2*d.a w.1)) * h w.1
  have sC : ContDiff ℝ ∞ (tangentMixedMultiplier d) :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have sQ : ContDiff ℝ ∞ (fun w : Plane => 2*d.a w.1) := contDiff_const.mul (d.sa.comp contDiff_fst)
  have hQ (z : Plane) : 2*d.a z.1 ≠ 0 := (mul_pos (by norm_num) (d.pa z.1)).ne'
  have sF : ContDiff ℝ ∞ F := (d.sp.mul d.smooth_w).mul (sh.comp contDiff_fst)
  have sG : ContDiff ℝ ∞ G := (d.sp.mul (sC.div sQ hQ)).mul (sh.comp contDiff_fst)
  exact ((((smooth_partialX _ (smooth_partialX _ sF)).add (smooth_partialX _ sF)).div_const 2).add
    (smooth_partialX _ (smooth_partialY _ sG))).continuous

set_option maxHeartbeats 2100000 in
/-- Equation (7) pairs the physical variance source with every periodic
H² adjoint. Density extends both sides from the smooth adjoint formula. -/
theorem tangentLocalVarianceSource_pairing_H2 (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (a b : BoundedContinuousFunction Plane ℝ) (h : ℝ → ℝ)
    (sh : ContDiff ℝ ∞ h) (ph : Function.Periodic h 1)
    (ha : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, a z = d.p z * d.w z)
    (hb : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      b z = d.p z * (tangentMixedMultiplier d z / (2*d.a z.1)))
    (hL : P) (hh : hL =ᵐ[μ] h)
    (g : E) (hg : g =ᵐ[ν] tangentLocalVarianceSource d h)
    (u : H) :
    let i₀ : PeriodicDerivativeIndex 2 := ⟨(0,0),by decide⟩
    ⟪g,u.val i₀⟫_ℝ = ⟪hL,periodicVarianceRiskOperator a b u⟫_ℝ := by
  intro i₀
  let Q := periodicSobolevCoordinate 1 1 2 i₀
  let F := (innerSL ℝ g).comp Q
  let G := (innerSL ℝ hL).comp (periodicVarianceRiskOperator a b)
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 2
  have eq (φ : smoothPeriodicFunctions 1 1) : F (j φ) = G (j φ) := by
    have hφ : (Q (j φ) : Plane → ℝ) =ᵐ[ν] φ.val :=
      smoothPeriodicHigherSobolevJet_coe 1 1 2 φ i₀
    have hr := periodicVarianceRiskOperator_on_smooth a b d hy φ ha hb
    have eF : F (j φ) = ∫ z, φ.val z * tangentLocalVarianceSource d h z ∂ν := by
      change ⟪g,Q (j φ)⟫_ℝ = _
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hφ,hg] with z hφz hgz
      rw [Real.inner_apply,hφz,hgz,mul_comm]
    have eG : G (j φ) = ∫ x in Icc 0 1, h x * tangentLocalVarianceRiskDensity d φ.val x := by
      change ⟪hL,periodicVarianceRiskOperator a b (j φ)⟫_ℝ = _
      rw [L2.inner_def, ← show μ = volume.restrict (Icc (0 : ℝ) 1) by simp [μ,cellMeasure]]
      apply integral_congr_ae
      filter_upwards [hh,hr] with x hhx hrx
      rw [Real.inner_apply,hhx,hrx]
    rw [eF,eG]
    have hrect : rectIntegral 1 1 (fun x y => φ.val (x,y) * tangentLocalVarianceSource d h (x,y)) =
        ∫ z, φ.val z * tangentLocalVarianceSource d h z ∂ν := by
      let f (z : Plane) := φ.val z * tangentLocalVarianceSource d h z
      have hf : Continuous f := φ.prop.1.continuous.mul (continuous_tangentLocalVarianceSource d sh)
      change rectIntegral 1 1 (fun x y => f (x,y)) = ∫ z, f z ∂ν
      rw [rectIntegral_eq_product_integral 1 1 f hf]
      simp [ν,μ,cellMeasure]
    rw [← hrect]
    have hP : PeriodicXY φ.val d.Lx d.Ly := by simpa only [hx,hy] using φ.prop.2
    have hH : Function.Periodic h d.Lx := by simpa only [hx] using ph
    simpa only [hx,hy,tangentLocalVarianceSource] using tangentLocalVarianceSource_pairing d φ.val h φ.prop.1 hP sh hH
  have h := (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 2).equalizer F.continuous G.continuous
    (funext eq)
  exact congrFun h u

end
end DufetelleMath.MathematicalFinance
