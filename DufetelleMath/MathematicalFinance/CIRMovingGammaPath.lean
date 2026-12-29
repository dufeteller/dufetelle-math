/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingGammaTest
import DufetelleMath.MathematicalFinance.CIRUniformVariableTimeEnergyGammaMoment

/-! Continuity of inverse tilted gamma tests and uniform control of their clamped Bochner representatives. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory

variable {ν rate T d : ℝ} {ψ ψx : ℝ → ℝ}
local notation "γ" => gammaMeasure ν rate
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
variable (hT : 0 < T) (α : C(Icc (0:ℝ) T,ℝ)) (hd : 0 < d) (ha : ∀ t, d ≤ α t)
local notation "pt" => clampTimeInterval hT.le
local notation "P[" h "," t "]" => cirMovingGammaClass h (hd.le.trans (ha t))

noncomputable def cirMovingGammaPath (hψ : MemLp ψ 2 γ) : C(Θ,H) where
  toFun t := P[hψ,t]
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hu : Continuous (fun x => |α x - α t|/d * ‖hψ.toLp ψ‖) := by fun_prop
    have hz : Tendsto (fun x => |α x - α t|/d * ‖hψ.toLp ψ‖) (nhds t) (nhds 0) := by
      simpa only [sub_self,abs_zero,zero_div,zero_mul] using (hu.tendsto t)
    refine squeeze_zero (fun _ => dist_nonneg) (fun u => ?_) hz
    rw [dist_eq_norm]
    exact norm_cirMovingGammaClass_sub_le hψ hd (ha u) (ha t)

theorem norm_cirMovingGammaPath_le (hψ : MemLp ψ 2 γ) :
    ‖cirMovingGammaPath α hd ha hψ‖ ≤ ‖hψ.toLp ψ‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    norm_cirMovingGammaClass_le hψ (hd.le.trans (ha t))

theorem exists_cirMovingGammaPath_class (g : C(Θ,H)) :
    ∃ b : Lp H ⊤ τ, ‖b‖ ≤ ‖g‖ ∧ (fun t => g (pt t)) =ᵐ[τ] b := by
  have hm : MemLp (fun t => g (pt t)) ⊤ τ :=
    memLp_top_of_bound (g.continuous.comp (clampTimeInterval hT.le).continuous).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun t => g.norm_coe_le_norm _)
  refine ⟨hm.toLp _,?_,hm.coeFn_toLp.symm⟩
  have hh : ∀ᵐ t ∂τ, ‖hm.toLp _ t‖ ≤ ‖g‖ :=
    hm.coeFn_toLp.mono fun t ht => (congrArg norm ht).trans_le (g.norm_coe_le_norm _)
  simpa only [ENNReal.toReal_top,inv_zero,Real.rpow_zero,one_mul] using
    Lp.norm_le_of_ae_bound (norm_nonneg g) hh

end DufetelleMath.MathematicalFinance
