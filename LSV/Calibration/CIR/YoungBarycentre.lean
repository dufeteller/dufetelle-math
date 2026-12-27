/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungTime

/-!
# Identification of the barycentre in Section 7.7
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)


def draw : Kernel Sample ℝ := narrowContinuousKernel Sample.law Sample.law_continuous
instance : IsMarkovKernel draw := by unfold draw; infer_instance

abbrev barycentre := draw ∘ₖ L.Y

def readLaw (g : BoundedContinuousFunction ℝ ℝ) : BoundedContinuousFunction Sample ℝ :=
  .mkOfBound ⟨fun a => ∫ y, g y ∂draw a,
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp
      Sample.law_continuous⟩ (‖g‖+‖g‖) (by
        have h (a : Sample) : ‖∫ y, g y ∂draw a‖ ≤ ‖g‖ :=
          (norm_integral_le_of_norm_le_const (ae_of_all _ g.norm_coe_le_norm)).trans (by simp)
        exact fun a b => (dist_le_norm_add_norm ..).trans (add_le_add (h a) (h b)))

def product {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : BoundedContinuousFunction α ℝ) (g : BoundedContinuousFunction β ℝ) :
    BoundedContinuousFunction (α × β) ℝ :=
  f.compContinuous ⟨Prod.fst,continuous_fst⟩ * g.compContinuous ⟨Prod.snd,continuous_snd⟩

theorem barycentre_test (f : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (g : BoundedContinuousFunction ℝ ℝ) :
    (∫ p, f p.1*g p.2 ∂(base D P μ ⊗ₘ L.barycentre)) =
      ∫ p, product f (readLaw g) p ∂L.mix := by
  refine (Measure.integral_compProd ((product f g).integrable
    (base D P μ ⊗ₘ L.barycentre))).trans ?_
  rw [Measure.integral_compProd ((product f (readLaw g)).integrable L.mix)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (∫ y, f z*g y ∂L.barycentre z) = ∫ a, f z*readLaw g a ∂L.Y z
  rw [integral_const_mul,integral_const_mul,Kernel.integral_comp (g.integrable (L.barycentre z))]
  rfl

theorem barycentre_eq : base D P μ ⊗ₘ L.barycentre = L.spaceTime := by
  refine Measure.ext_of_integral_mul_boundedContinuousFunction fun f g => ?_
  rw [L.barycentre_test]
  refine tendsto_nhds_unique (L.equation_thirty_eight (product f (readLaw g))) ?_
  refine (L.spaceTime_limit (product f g)).congr (fun n => ?_)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact integral_const_mul (f z) (fun y => g y)

end Young

end FirstMoment

end
end LSV.Calibration.CIR
