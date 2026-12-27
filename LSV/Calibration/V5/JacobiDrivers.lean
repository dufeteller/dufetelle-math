/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.FactorRealization
import LSV.Calibration.V5.JacobiTheorem

/-!
# Jacobi calibration on either prescribed Brownian pair
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section


namespace Jacobi

variable {H : Inputs}

theorem independent_bounds (H : Inputs) :
    LocalFactorBounds (FactorDrivers.independent (data H)) := by
  have hj : ContDiffOn ℝ 1 (J H) (I H) := by unfold J L R; fun_prop
  exact local_of_smooth (b := fun y => H.κ*(H.θ-y)) (e := fun y => H.σ*√(J H y))
    (r := fun _ => 0) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id))
    (contDiffOn_const.mul (hj.sqrt fun _ hy => (J_pos H hy).ne')) contDiffOn_const

/-- On the interior these are exactly the two leveraged Jacobi return amplitudes. -/
theorem original {O : Orders H} {B : Bounds O.potential (directions H)}
    {A : Target (data H)} {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
    (S : Solution A B μ Q) (t x : ℝ) {y : ℝ} (hy : y ∈ I H) :
    let L := √(H.a (t,x)/(data H).physical S.p (t,x))
    (FactorDrivers.coefficients S).priceB (t,x,y) =
      exp x * L * (H.ρ * √(J H y)) ∧
    (FactorDrivers.coefficients S).priceU (t,x,y) =
      exp x * L * √(y - H.ρ^2 * J H y) := by
  have he : (data H).factorRho (t,x,y) = corr H y := by
    simp only [Data.factorRho,Data.anchored,show y ∈ (data H).I from hy,ite_true]
    rfl
  have hv : (data H).variance S.p (t,x,y) = H.a (t,x)/(data H).physical S.p (t,x)*y := by
    rw [← Data.physical_eq,div_mul_eq_mul_div]
    rfl
  dsimp only [FactorDrivers.coefficients,Data.cash]
  rw [he,hv,sqrt_mul' _ (pos H hy).le,← direct H hy,← orthogonal H hy]
  constructor <;> ring

/-- Both solution maps reproduce one and the same calibrated law. -/
theorem Orders.both_drivers.{u} (O : Orders H) (A : Target (data H))
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hi : O.Initial μ) :
    ∃ B : Bounds O.potential (directions H),
      (∀ r : ℝ, B.Allows r ↔ 1 < r ∧ r < 2*O.endpoint/(1+O.endpoint)) ∧
      ∃ S : Solution A B μ (A.prices μ), Selected S ∧ S.Calibrated ∧
        StronglyRealizable.{u} S ∧ FactorDrivers.StronglyRealizable.{u} S := by
  obtain ⟨B,hB,S,h,hc,hs⟩ := O.existence.{u} A μ hi
  have h₀ := B.scaleIntegrable_of_bounded (A.prices μ) (C := scale H) (fun _ => le_rfl)
  exact ⟨B,hB,S,h,hc,hs,FactorDrivers.strongly_realizable h
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩) (independent_bounds H).unique h₀⟩

end Jacobi

end
end LSV.Calibration.V5
