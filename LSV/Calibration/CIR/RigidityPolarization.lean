/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityDetermination

/-!
# A countable diagonal criterion for the symmetric measure identity (42)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Rigidity
variable {α : Type*} [MeasurableSpace α] {A B : Measure α} {p : α → ℝ}

variable {K S : Measure ℝ} {Γ : Measure (ℝ × ℝ)}

open scoped ContDiff
variable {a b c d : ℚ} {n : ℕ} {x : ℝ}

variable {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]


def diagonal (μ : Measure (ℝ × ℝ)) (f : ℝ → ℝ) := ∫ z, f z.1*f z.2 ∂μ

def TestsAgree (μ ν : Measure (ℝ × ℝ)) :=
  ∀ (a b c d : ℚ) (n : ℕ),
    diagonal μ (probe a b n) = diagonal ν (probe a b n) ∧
    diagonal μ (probe a b n + probe c d n) = diagonal ν (probe a b n + probe c d n)

theorem tensor_int (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (a b c d : ℚ) (n : ℕ) :
    Integrable (tensor a b c d n) μ := by
  refine (integrable_const (1:ℝ)).mono'
    (((probe_smooth a b n).continuous.measurable.comp measurable_fst).mul
      ((probe_smooth c d n).continuous.measurable.comp measurable_snd)).aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  have h₁ := probe_range a b n z.1
  have h₂ := probe_range c d n z.2
  rw [tensor,Real.norm_of_nonneg (mul_nonneg h₁.1 h₂.1)]
  exact (mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2

theorem polarization (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (a b c d : ℚ) (n : ℕ) :
    (∫ z, tensor a b c d n z ∂(μ+μ.map Prod.swap)) =
      diagonal μ (probe a b n+probe c d n) - diagonal μ (probe a b n) -
      diagonal μ (probe c d n) := by
  have hi := tensor_int μ a b a b n
  have hj := tensor_int μ c d c d n
  have hm := tensor_int μ a b c d n
  have hn := tensor_int μ c d a b n
  have hh : diagonal μ (probe a b n+probe c d n) =
      ∫ z, tensor a b a b n z+tensor c d c d n z+
        (tensor a b c d n z+tensor c d a b n z) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply,tensor]
    ring
  rw [hh,integral_add (hi.fun_add hj) (hm.fun_add hn),integral_add hi hj,integral_add hm hn,
    integral_add_measure hm (tensor_int _ _ _ _ _ _),
    integral_map measurable_swap.aemeasurable (tensor_int _ _ _ _ _ _).aestronglyMeasurable]
  have he : (fun z : ℝ × ℝ => tensor a b c d n z.swap) = tensor c d a b n :=
    funext fun _ => mul_comm _ _
  rw [he]
  change _ = _ - (∫ z, tensor a b a b n z ∂μ) - (∫ z, tensor c d c d n z ∂μ)
  ring

omit [IsFiniteMeasure μ] in
theorem Interior.symm (h : Interior μ) : Interior (μ+μ.map Prod.swap) :=
  ae_add_measure_iff.mpr ⟨h,(ae_map_iff measurable_swap.aemeasurable (by measurability)).mpr
    (h.mono fun _ hz => hz.symm)⟩

theorem TestsAgree.symmetry (h : TestsAgree μ ν) (hμ : Interior μ) (hν : Interior ν) :
    μ+μ.map Prod.swap = ν+ν.map Prod.swap := by
  refine tensor_ext hμ.symm hν.symm fun a b c d n => ?_
  rw [polarization,polarization,(h a b c d n).1,(h c d a b n).1,(h a b c d n).2]


end Rigidity

end
end LSV.Calibration.CIR
