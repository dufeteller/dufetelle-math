/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

/-! Reconstruction of square-integrable finite-dimensional coordinate fields. -/

open Filter MeasureTheory
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι] [DecidableEq ι]

local notation "H" => (Lp ℝ 2 μ : Type _)
local notation "E" => EuclideanSpace ℝ ι

private noncomputable def axis (i : ι) : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 i (1 : ℝ))

private theorem axis_apply (i j : ι) (x : ℝ) : axis i x j = if j = i then x else 0 := by
  by_cases h : j = i <;> simp [axis,h]

/-- Assemble a finite family of square-integrable real coordinates into a
square-integrable Euclidean field. -/
noncomputable def assembleBochnerCoordinates (u : ι → H) : Lp E 2 μ :=
  ∑ i, (axis i).compLpL 2 μ (u i)

theorem assembleBochnerCoordinates_ae (u : ι → H) :
    assembleBochnerCoordinates u =ᵐ[μ] fun x => WithLp.toLp 2 (fun i => u i x) := by
  have he (i : ι) := (axis i).coeFn_compLpL (u i)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (axis i).compLpL 2 μ (u i)),
    (ae_all_iff.2 he)] with x hs hu
  change (∑ i, (axis i).compLpL 2 μ (u i)) x = _
  rw [hs]
  simp only [Finset.sum_apply]
  ext j
  let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => ℝ) j
  change P (∑ i, (axis i).compLpL 2 μ (u i) x) = u j x
  rw [map_sum]
  simp only [hu]
  change (∑ i, axis i (u i x) j) = u j x
  simp [axis_apply]

/-- Pointwise coordinate convergence in Bochner norm gives convergence
of the reconstructed finite Euclidean field. -/
theorem tendsto_assembleBochnerCoordinates {κ : Type*} {l : Filter κ} {u : κ → ι → H} {v : ι → H}
    (h : ∀ i, Tendsto (fun n => u n i) l (𝓝 (v i))) :
    Tendsto (fun n => assembleBochnerCoordinates (u n)) l (𝓝 (assembleBochnerCoordinates v)) := by
  unfold assembleBochnerCoordinates
  exact tendsto_finsetSum _ (fun i _ => ((axis i).compLpL 2 μ).continuous.continuousAt.tendsto.comp (h i))

end DufetelleMath.Analysis
