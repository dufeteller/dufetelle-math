/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicVarianceSourcePairingH2
import DufetelleMath.MathematicalFinance.PeriodicEnergyAdjointDifference

/-! Physical source pairing at each time and for the terminal adjoint. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace DufetelleMath.MathematicalFinance
noncomputable section

private abbrev Plane := ℝ × ℝ
private abbrev μ := cellMeasure 1
private abbrev ν := μ.prod μ
private abbrev τ (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
private abbrev E := ↥(PeriodicRectangleL2 1 1)
private abbrev P := ↥(Lp ℝ 2 μ)
private abbrev V := ↥(periodicSobolevH1 1 1)
private abbrev H := ↥(periodicSobolevHn 1 1 2)
private abbrev Y (T : ℝ) := ↥(Lp (V →L[ℝ] ℝ) 2 (τ T))

/-- Include a square-integrable spatial source into the energy dual by
testing against the value coordinate of the weak jet. -/
def periodicUnitPivotToEnergyDual : E →L[ℝ] (V →L[ℝ] ℝ) :=
  (((ContinuousLinearMap.compL ℝ V E ℝ).flip
    ((ContinuousLinearMap.fst ℝ E (E × E)).comp (periodicSobolevH1 1 1).subtypeL))).comp (innerSL ℝ)

set_option maxHeartbeats 1350000 in
/-- Time integration of the fibre risk formula on a second-order Bochner
jet uses the original first-order pairing with the local variance source. -/
theorem periodicBochnerVarianceSource_pairing_H2 {T : ℝ}
    (d : ℝ → TorusLSVData) (a b : ℝ → BoundedContinuousFunction Plane ℝ)
    (ha : AEStronglyMeasurable a (τ T)) (hb : AEStronglyMeasurable b (τ T))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂τ T, ‖a t‖ + ‖b t‖ ≤ C)
    (φ : ℝ → ℝ → ℝ) (h : Lp P 2 (τ T)) (g : Lp E 2 (τ T)) (v : Lp H 2 (τ T))
    (weakSource : Y T) (weakAdjoint : Lp V 2 (τ T))
    (hWeakSource : weakSource =ᵐ[τ T] fun t => periodicUnitPivotToEnergyDual (g t))
    (hWeakAdjoint : weakAdjoint =ᵐ[τ T] fun t =>
      periodicSobolevHnToH1 1 1 (by decide : 1 ≤ 2) (v t))
    (hPhys : ∀ᵐ t ∂τ T, (d t).Lx = 1 ∧ (d t).Ly = 1 ∧
      ContDiff ℝ ∞ (φ t) ∧ Function.Periodic (φ t) 1 ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, a t z = (d t).p z * (d t).w z) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        b t z = (d t).p z * (tangentMixedMultiplier (d t) z / (2 * (d t).a z.1))) ∧
      ((h t : ℝ → ℝ) =ᵐ[μ] φ t) ∧
      ((g t : Plane → ℝ) =ᵐ[ν] tangentLocalVarianceSource (d t) (φ t))) :
    let R := periodicBochnerVarianceRiskOperator a b ha hb C hC
    (∫ t in Ioc 0 T, weakSource t (weakAdjoint t)) =
      ∫ t in Ioc 0 T, ∫ x, h t x * R v t x ∂μ := by
  intro R
  have hR : R v =ᵐ[τ T] fun t => periodicVarianceRiskOperator (a t) (b t) (v t) := by
    dsimp only [R,periodicBochnerVarianceRiskOperator]
    exact Analysis.lpOperatorFamily_coe _ _ _ _ v
  apply integral_congr_ae
  filter_upwards [hWeakSource,hWeakAdjoint,hR,hPhys] with t hJt hQt hRt hp
  obtain ⟨hx,hy,hs,ht,hax,hbx,hh,hg⟩ := hp
  rw [hJt,hQt,hRt]
  change ⟪g t,(v t).val (⟨(0,0),by decide⟩ : PeriodicDerivativeIndex 2)⟫_ℝ =
    ∫ x, h t x * periodicVarianceRiskOperator (a t) (b t) (v t) x ∂μ
  rw [tangentLocalVarianceSource_pairing_H2 (d t) hx hy (a t) (b t) (φ t) hs ht hax hbx
    (h t) hh (g t) hg (v t), L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => Real.inner_apply _ _)

set_option maxHeartbeats 1050000 in
/-- The canonical physical adjoint applied to an energy source is the
terminal payoff along the exact inverse of the weak graph operator. -/
theorem periodicUnitEnergyTerminalDual_eq_integral {T : ℝ} (hT : 0 ≤ T)
    (L : periodicEnergyGraph 1 1 T →L[ℝ] Y T) (hL : L.IsInvertible)
    (Φ : E →L[ℝ] ℝ) (f : Y T) :
    periodicUnitEnergyTerminalDual hT L Φ f =
      ∫ t in Ioc 0 T, f t (periodicUnitEnergyAdjoint hT L Φ t) := by
  have h := periodicUnitEnergyAdjoint_pair hT L hL Φ (L.inverse f)
  have e : L (L.inverse f) = f := hL.self_apply_inverse f
  let payoffIntegral (g : Y T) := ∫ t in Ioc 0 T, g t (periodicUnitEnergyAdjoint hT L Φ t)
  have hp : payoffIntegral (L (L.inverse f)) = Φ (periodicEnergyTerminalTrace zero_lt_one zero_lt_one hT (L.inverse f)) := h
  exact hp.symm.trans (congrArg payoffIntegral e)


end
end DufetelleMath.MathematicalFinance
