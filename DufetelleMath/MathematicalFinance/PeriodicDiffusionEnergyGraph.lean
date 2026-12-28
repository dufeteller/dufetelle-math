/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicEnergyOperator
import DufetelleMath.MathematicalFinance.PeriodicHeatEnergy
import Foundations.Analysis.LinearContinuation

/-! Invertibility for constant periodic diffusion on the full Bochner energy graph. -/

open MeasureTheory Set LSV
open scoped InnerProductSpace

namespace DufetelleMath.MathematicalFinance

set_option maxHeartbeats 250000 in
/-- Constant periodic advection-diffusion is onto the space of Bochner
square-integrable dual sources on the zero-trace graph. -/
theorem exists_periodic_diffusion_preimage {Lx Ly T : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T)
    (κ β : ℝ) (hκ : 0 < κ)
    (F : Lp (periodicSobolevHminusOne Lx Ly) 2 (volume.restrict (Ioc 0 T))) :
    ∃ G : periodicEnergyGraph Lx Ly T, periodicEnergyOperator (periodicConstantDiffusionForm Lx Ly κ β 0) G = F := by
  let V := periodicSobolevHminusOne Lx Ly
  let _ : NormedAddCommGroup V :=
    inferInstanceAs (NormedAddCommGroup (periodicSobolevH1 Lx Ly →L[ℝ] ℝ))
  let f (s : ℝ) : V := F s
  have iF : MemLp f 2 (volume.restrict (Ioc 0 T)) := Lp.memLp F
  have solved := exists_periodic_diffusion_energy hx hy hT κ β hκ f iF
  dsimp only at solved
  rcases solved with ⟨u,g,solved⟩
  exact exists_periodicEnergyOperator_preimage (Lx := Lx) (Ly := Ly) (T := T)
    (periodicConstantDiffusionForm Lx Ly κ β 0) F u g solved.2.2.1 solved.2.2.2.1
    solved.2.2.2.2.1 solved.2.2.2.2.2

/-- The constant diffusion operator is bijective on the zero-trace Bochner
energy graph. The drift is skew in the real energy pairing. -/
theorem periodic_diffusionEnergyOperator_bijective {Lx Ly T : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T)
    (κ β : ℝ) (hκ : 0 < κ) :
    Function.Bijective (periodicEnergyOperator (T := T) (periodicConstantDiffusionForm Lx Ly κ β 0)) := by
  let A := periodicConstantDiffusionForm Lx Ly κ β 0
  have eA (v : periodicSobolevH1 Lx Ly) : A v v = κ * (‖v.val.2.1‖ ^ 2 + ‖v.val.2.2‖ ^ 2) := by
    simp only [A, periodicConstantDiffusionForm_apply, periodicSobolevH1_inner_partialX_self hx.le,
      zero_mul, zero_add, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  refine ⟨periodicEnergyOperator_injective_of_form hT A ?_ ?_, ?_⟩
  · intro v
    rw [eA]
    exact mul_nonneg hκ.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro v h₀ hzero
    have hgrad := (mul_eq_zero.mp ((eA v).symm.trans hzero)).resolve_left hκ.ne'
    have hX : ‖v.val.2.1‖ = 0 := by nlinarith [norm_nonneg v.val.2.1, sq_nonneg ‖v.val.2.2‖]
    have hY : ‖v.val.2.2‖ = 0 := by nlinarith [norm_nonneg v.val.2.2, sq_nonneg ‖v.val.2.1‖]
    exact Subtype.ext (Prod.ext h₀ (Prod.ext (norm_eq_zero.mp hX) (norm_eq_zero.mp hY)))
  · exact exists_periodic_diffusion_preimage hx hy hT κ β hκ

/-- The constant-coefficient problem gives a bounded linear isomorphism
between the zero-trace energy space and the Bochner dual source space. -/
theorem periodic_diffusionEnergyOperator_isInvertible {Lx Ly T : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T)
    (κ β : ℝ) (hκ : 0 < κ) :
    (periodicEnergyOperator (T := T) (periodicConstantDiffusionForm Lx Ly κ β 0)).IsInvertible := by
  let μ := volume.restrict (Ioc 0 T)
  let H := periodicSobolevH1 Lx Ly
  let X := periodicEnergyGraph Lx Ly T
  let Y := Lp (H →L[ℝ] ℝ) 2 μ
  let B : X →L[ℝ] Y := periodicEnergyOperator (periodicConstantDiffusionForm Lx Ly κ β 0)
  have hb : Function.Bijective B := periodic_diffusionEnergyOperator_bijective hx hy hT κ β hκ
  have cX : CompleteSpace X := completeSpace_periodicEnergyGraph Lx Ly T
  have cY : CompleteSpace Y := inferInstanceAs (CompleteSpace (Lp (H →L[ℝ] ℝ) 2 μ))
  exact @Analysis.isInvertible_of_bijective X Y inferInstance inferInstance inferInstance inferInstance cX cY B hb

end DufetelleMath.MathematicalFinance
