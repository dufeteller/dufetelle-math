/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicEnergyPivotTrace
import DufetelleMath.MathematicalFinance.TangentHigherTerminalAdjoint
import DufetelleMath.MathematicalFinance.PeriodicHigherEnergyEmbedding

/-! Compatibility of the weak pivot terminal trace and the higher Sobolev terminal trace. -/

open MeasureTheory Set LSV
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev U (s : ℕ) := ↥(periodicSobolevHn 1 1 s)
private abbrev E := ↥(PeriodicRectangleL2 1 1)
private abbrev H := ↥(periodicSobolevH1 1 1)
private abbrev ν (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
private abbrev Z (T : ℝ) := ↥(periodicEnergyGraph 1 1 T)
private abbrev X (T : ℝ) (s : ℕ) := ↥(periodicHigherEnergyGraph 1 1 T s)
private abbrev V (T : ℝ) := ↥(Lp (H →L[ℝ] ℝ) 2 (ν T))
private abbrev Y (T : ℝ) (s : ℕ) := ↥(Lp (U s) 2 (ν T))

/-- Take the order-zero coordinate of the periodic Sobolev jet. -/
def periodicUnitSobolevPivotValue (s : ℕ) : U s →L[ℝ] E :=
  (ContinuousLinearMap.proj (⟨(0,0), by simp⟩ : PeriodicDerivativeIndex s)).comp (periodicSobolevHn 1 1 s).subtypeL

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The weak and higher continuous traces have the same terminal pivot
value on every higher-regularity trajectory. -/
theorem periodicEnergyTerminalTrace_comp_higherGraph {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (u : X T s) :
    periodicEnergyTerminalTrace zero_lt_one zero_lt_one hT (periodicHigherEnergyToEnergyGraph 1 1 T s u) =
      periodicUnitSobolevPivotValue (s+1) (periodicHigherTerminalTrace hT s u) := by
  let z := periodicHigherEnergyToEnergyGraph 1 1 T s u
  let f := (exists_periodicEnergyGraph_bounded_trace (x := 1) (y := 1) zero_lt_one zero_lt_one hT).choose z
  let R := periodicUnitSobolevPivotValue (s+1)
  let F := periodicHigherContinuousTrace hT s u
  let g : C(↥(Icc 0 T),E) := ⟨fun t => R (F t), R.continuous.comp F.continuous⟩
  have hf := (exists_periodicEnergyGraph_bounded_trace (x := 1) (y := 1) zero_lt_one zero_lt_one hT).choose_spec z
  have hg := periodicHigherContinuousTrace_spec hT s u
  have h₀ : f ⟨0,left_mem_Icc.mpr hT⟩ = g ⟨0,left_mem_Icc.mpr hT⟩ := by
    change f ⟨0,left_mem_Icc.mpr hT⟩ = R (F ⟨0,left_mem_Icc.mpr hT⟩)
    rw [hf.1,hg.1,map_zero]
  let J := periodicSobolevHnToH1 1 1 (show 1 ≤ s+2 by omega)
  have hz : z.val.1 = J.compLpL 2 (ν T) u.val.1 := rfl
  have h : (fun t => f (Analysis.clampTimeInterval hT t)) =ᵐ[ν T]
      fun t => g (Analysis.clampTimeInterval hT t) := by
    have hz' : z.val.1 =ᵐ[ν T] fun t => J (u.val.1 t) := by
      rw [hz]
      exact J.coeFn_compLpL u.val.1
    filter_upwards [hf.2,hg.2,hz'] with t ht ht' hj
    change f (Analysis.clampTimeInterval hT t) = R (F (Analysis.clampTimeInterval hT t))
    change f (Analysis.clampTimeInterval hT t) = (z.val.1 t).val.1 at ht
    change F (Analysis.clampTimeInterval hT t) =
      periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1)) (u.val.1 t) at ht'
    rw [ht,ht',hj]
    rfl
  have he : f = g := Analysis.eq_of_ae_eq_clamped_of_eq_initial hT f g h₀ h
  change f ⟨T,right_mem_Icc.mpr hT⟩ = g ⟨T,right_mem_Icc.mpr hT⟩
  exact DFunLike.congr_fun he _

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The weak integral adjoint evaluates sources of compatible higher
equations against the same terminal payoff. -/
theorem periodicEnergyTerminalAdjoint_pairs_higher_source {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (L : Z T →L[ℝ] V T) (K : X T s →L[ℝ] Y T s)
    (hc : (periodicLpHnToHminusOne 1 1 T s).comp K =
      L.comp (periodicHigherEnergyToEnergyGraph 1 1 T s))
    (Φ : E →L[ℝ] ℝ) (w : Lp H 2 (ν T))
    (hw : ∀ z : Z T, (∫ t, (L z) t (w t) ∂ν T) =
      Φ (periodicEnergyTerminalTrace zero_lt_one zero_lt_one hT z))
    (u : X T s) :
    (∫ t, (periodicLpHnToHminusOne 1 1 T s (K u)) t (w t) ∂ν T) =
      Φ (periodicUnitSobolevPivotValue (s+1) (periodicHigherTerminalTrace hT s u)) := by
  have he : periodicLpHnToHminusOne 1 1 T s (K u) =
      L (periodicHigherEnergyToEnergyGraph 1 1 T s u) := DFunLike.congr_fun hc u
  exact (congrArg (fun f : V T => ∫ t, f t (w t) ∂ν T) he).trans
    ((hw _).trans (congrArg Φ (periodicEnergyTerminalTrace_comp_higherGraph hT s u)))

end
end DufetelleMath.MathematicalFinance
