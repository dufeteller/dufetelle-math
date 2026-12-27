/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.LimitSobolevEnergy
import LSV.PositiveFactor.Scaffold.SobolevWeights
import LSV.SpaceTimeWeightedRootChain

/-! From the genuine limiting factor energy to the weighted log root.
The transported derivative uses the same energy and target weights only. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston

/-- Scalar cancellation, valid including the zero-density set. -/
theorem positive_transport_energy_identity (s y D p : ℝ) (hy : 0 < y) :
    (s^2*y)*(D/y)^2/p = (s^2/y)*D^2/p := by
  have he : (s^2*y)*(D/y)^2 = (s^2/y)*D^2 := by
    field_simp [hy.ne'] <;> ring
  rw [he]

/-- On the common limit, derive the two factor-root budgets from the one
raw derivative and its perspective energy. No second raw derivative is
introduced for the transport. -/
theorem positive_weighted_log_factor_root (T δ : ℝ)
    (p S : PositiveSpaceTime → ℝ) (hp : Integrable p ((volume.restrict (Icc δ T)).prod volume))
    (hp0 : 0 ≤ p) (hS : ∀ w, 0 < S w)
    (D : FactorDerivative T δ p (fun w => p w/(S w^2/Real.exp w.2.2)))
    (r : ℝ) (hr : 1 < r) (hr2 : r < 2)
    (hMa : Integrable (fun w => p w*(S w^2/Real.exp w.2.2)^(-(r/(2-r))))
      ((volume.restrict (Icc δ T)).prod volume))
    (hMb : Integrable (fun w => p w*(S w^2*Real.exp w.2.2)^(-(r/(2-r))))
      ((volume.restrict (Icc δ T)).prod volume)) :
    let κ := volume.restrict (Icc δ T)
    let Y := fun w => rootGradient (1/r) (p w) (D.field w)
    MemLp (fun w => (p w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume) ∧
      MemLp Y (ENNReal.ofReal r) (κ.prod volume) ∧
      Integrable (fun w => |Real.exp (-w.2.2)*Y w|^r) (κ.prod volume) ∧
      (∀ᵐ t ∂κ, HasWeakDirectionalDerivative (fun z => (p (t,z))^(1/r))
        (fun z => Y (t,z)) (0,1)) := by
  intro κ Y
  let a := fun w : PositiveSpaceTime => S w^2/Real.exp w.2.2
  let b := fun w : PositiveSpaceTime => S w^2*Real.exp w.2.2
  have ha (w : PositiveSpaceTime) : 0 < a w := by dsimp [a]; exact div_pos (sq_pos_of_pos (hS w)) (Real.exp_pos _)
  have hb (w : PositiveSpaceTime) : 0 < b w := by dsimp [b]; exact mul_pos (sq_pos_of_pos (hS w)) (Real.exp_pos _)
  have hz : ∀ᵐ w ∂κ.prod volume, p w = 0 → D.field w = 0 :=
    ae_of_all _ (fun w hw => D.zero_weight w (by simp [hw]))
  have hE : Integrable (fun w => a w*(D.field w)^2/p w) (κ.prod volume) := by
    refine D.energy.congr (ae_of_all _ (fun w => ?_))
    change (D.field w)^2/(p w/a w) = a w*(D.field w)^2/p w
    rw [div_div_eq_mul_div, mul_comm ((D.field w)^2) (a w)]
  obtain ⟨hpR,hYR,hy,_⟩ := spaceTime_weighted_root_chain κ p D.field a hp D.integrable
    (ae_of_all _ hp0) (ae_of_all _ ha) hz (0,1) D.weak r hr hr2 hE hMa
  let DY := fun w => Real.exp (-w.2.2)*D.field w
  have hEY : Integrable (fun w => b w*(DY w)^2/p w) (κ.prod volume) := by
    refine hE.congr (ae_of_all _ (fun w => ?_))
    dsimp [a,b,DY]
    rw [Real.exp_neg, ← div_eq_inv_mul]
    exact (positive_transport_energy_identity (S w) (Real.exp w.2.2) (D.field w) (p w) (Real.exp_pos _)).symm
  have hZY : ∀ᵐ w ∂κ.prod volume, p w = 0 → DY w = 0 :=
    hz.mono (fun w hw hpw => by simp [DY,hw hpw])
  have hiY := (weighted_rootGradient_integral_estimate p DY b r hr hr2
    (ae_of_all _ hp0) (ae_of_all _ hb) hZY hEY hMb).1
  have hY : Integrable (fun w => |Real.exp (-w.2.2)*Y w|^r) (κ.prod volume) := by
    convert hiY using 1
    ext w
    unfold Y rootGradient DY
    congr 2
    ring
  exact ⟨hpR,hYR,hY,hy⟩

end
end LSV.PositiveFactor.Scaffold
