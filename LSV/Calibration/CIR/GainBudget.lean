/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainFamily
import LSV.Calibration.CIR.DynamicParts

/-!
# Both terms of (17) on the weighted time and price law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Morrey (Whole Smoothed err dx)
variable {s C : ℝ} (G : Smoothed D.T U.F.Z.Q U.F.q.q U.J s m C)


theorem power_budget {f : Field} (h : Whole D.T U.F.Z.Q m C f) :
    Budget U.law (fun z => |f z|^(m:ℝ)) C := by
  have hm : Measurable (fun z : ℝ × ℝ => z.1^U.F.m * |f z|^(m:ℝ)) :=
    (measurable_fst.pow_const _).mul ((continuous_abs.measurable.comp h.1).pow_const _)
  have he := U.F.paid_transfer (fun z => |f z|^(m:ℝ))
  obtain ⟨hi,hb⟩ := U.F.price_bound hm h.2.2.1 (by
    filter_upwards [h.2.1,ae_restrict_mem measurableSet_Ioc] with t ht hu
    have := hu.1
    refine ⟨fun _ => by positivity,ht.const_mul _,?_⟩
    rw [integral_const_mul,U.power]
    exact le_rfl)
  exact ⟨he.1.mpr hi,he.2.trans_le (hb.trans h.2.2.2)⟩

theorem estimate_seventeen (n : ℕ) :
    Budget U.law (fun z => |(U.J z-G.W n z)/Flux.radius n^s|^(m:ℝ)) C ∧
    Budget U.law (fun z => |G.V n z/Flux.radius n^(s-1)|^(m:ℝ)) C :=
  ⟨U.power_budget (G.residual n),U.power_budget (G.slope n)⟩

theorem flux_parts (n : ℕ) {f g : Field}
    (hd : ∀ᵐ t ∂Fisher.times D.T, SectionDerivative univ (fun x => f (t,x)) (fun x => g (t,x)))
    (hi : Integrable (fun z => G.W n z*f z) U.law)
    (hj : Integrable (fun z => G.V n z*f z) U.law)
    (hk : Integrable (fun z => G.W n z*g z) U.law) :
    (∫ z, G.W n z*g z ∂U.law) = -(∫ z, G.V n z*f z ∂U.law) := by
  rw [U.paid_integral hk,U.paid_integral hj,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hd,U.paid_rows hi,U.paid_rows hj,U.paid_rows hk,G.derivative n,
    ae_restrict_mem measurableSet_Ioc] with t ht ht₁ ht₂ ht₃ ht₄ hs
  rw [Score.line_parts U.F.q hs (g := fun x => G.W n (t,x)) (G := fun x => G.V n (t,x))
    ht₄ ht ht₁ ht₂ ht₃,mul_neg]
end Quadratic.Construction
end
end LSV.Calibration.CIR
