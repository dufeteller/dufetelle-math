/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.InitialProjection
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Coupling the prescribed scalar process with the initial joint law

Sample the original factor conditional on the initial scalar value. This
changes neither the scalar law nor the given joint distribution. The
auxiliary probability space is used only for estimating an ordinary integral.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Joint realization with no independence assumption on the initial pair. -/
theorem couple_initial (μ : ProbabilityMeasure (ℝ × ℝ))
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Z : Ω → ℝ) (hZ : Measurable Z)
    (h₀ : ν.map Z = (μ : Measure (ℝ × ℝ)).fst) :
    ∃ π : Measure (Ω × ℝ), IsProbabilityMeasure π ∧
      π.map Prod.fst = ν ∧
      π.map (fun p => (Z p.1,p.2)) = (μ : Measure (ℝ × ℝ)) := by
  let κ := (μ : Measure (ℝ × ℝ)).condKernel
  let π := ν ⊗ₘ (κ.comap Z hZ)
  have he : (μ : Measure (ℝ × ℝ)).fst ⊗ₘ κ = (μ : Measure (ℝ × ℝ)) :=
    Measure.disintegrate _ _
  refine ⟨π,inferInstance,Measure.fst_compProd _ _,?_⟩
  apply Measure.ext_prod
  intro s t hs ht
  have hm : Measurable (fun p : Ω × ℝ => (Z p.1,p.2)) :=
    (hZ.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hm (hs.prod ht)]
  change π ((Z ⁻¹' s) ×ˢ t) = _
  unfold π
  rw [Measure.compProd_apply_prod (hZ hs) ht]
  calc
    _ = ∫⁻ x in s, κ x t ∂(ν.map Z) := (setLIntegral_map hs (κ.measurable_coe ht) hZ).symm
    _ = ((μ : Measure (ℝ × ℝ)).fst ⊗ₘ κ) (s ×ˢ t) := by
      rw [h₀, Measure.compProd_apply_prod hs ht]
    _ = _ := by rw [he]

namespace Start
variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]
variable (S : Start P ι) (μ : ProbabilityMeasure (ℝ × ℝ))

/-- The only stochastic input is the scalar process, already fixed before
the coupled Galerkin construction. No density of μ is needed. -/
theorem direct_initialization (hμ : P.Initial μ) {ε : ℝ} (hε : 0 < ε)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (Z : Ω → ℝ) (hZ : Measurable Z)
    (h₀ : ν.map Z = (μ : Measure (ℝ × ℝ)).fst)
    (Q : ℕ → ProbabilityMeasure ℝ) (X : ℕ → Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (hQ : ∀ n, ν.map (X n) = (Q n : Measure ℝ))
    (hx : ∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ θ : ι → ℝ,
      corrected ((S.stage n).raw (Q n)) ε θ = S.initial μ ∧
      (S.stage n).energy (Q n) ε θ ≤
        S.L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + δ := by
  obtain ⟨π,hπ,hfst,hmap⟩ := couple_initial μ ν Z hZ h₀
  let W (p : Ω × ℝ) := (Z p.1,p.2)
  have hW : Measurable W := (hZ.comp measurable_fst).prodMk measurable_snd
  have hmap' (n : ℕ) : π.map (X n ∘ Prod.fst) = (Q n : Measure ℝ) := by
    rw [← Measure.map_map (hX n) measurable_fst,hfst,hQ]
  have h := S.energy_eventually μ π W hW hmap hμ hε Q (fun n => X n ∘ Prod.fst)
    (fun n => (hX n).comp measurable_fst) hmap' (ae_of_all _ fun p => hx p.1) hδ
  exact h.mono fun n hn => ⟨_, S.initial_moments μ hε Q n, hn⟩

end Start
end
end LSV.Interval
