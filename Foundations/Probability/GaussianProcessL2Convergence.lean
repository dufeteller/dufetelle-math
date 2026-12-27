/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.GaussianLawConvergence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Finite-dimensional Gaussian laws under componentwise convergence in quadratic mean. -/

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- All finite projections of a Gaussian process remain Gaussian under
componentwise convergence in quadratic mean. -/
theorem isGaussianProcess_of_tendsto_L2
    {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → I → Lp ℝ 2 μ} {Y : I → Lp ℝ 2 μ}
    (hX : ∀ n, IsGaussianProcess (fun i => (X n i : Ω → ℝ)) μ)
    (hY : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (Y i))) :
    IsGaussianProcess (fun i => (Y i : Ω → ℝ)) μ := by
  classical
  refine ⟨fun I₀ => ?_⟩
  let f := fun (V : I → Lp ℝ 2 μ) ω (i : I₀) => V i ω
  have hf (V : I → Lp ℝ 2 μ) : AEMeasurable (f V) μ :=
    AEMeasurable.of_eval (fun i => (Lp.aestronglyMeasurable (V i)).aemeasurable)
  refine ⟨hf Y,isGaussian_of_isGaussian_map (fun K => ?_)⟩
  let c := fun (i : I₀) => K (Pi.single i 1)
  have hExp (w : I₀ → ℝ) : K w = ∑ i,c i*w i := by
    rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : I₀ => ℝ) K w]
    apply Finset.sum_congr rfl
    intro i _
    change (K.comp (ContinuousLinearMap.single ℝ (fun _ : I₀ => ℝ) i)) (w i) = _
    rw [mul_comm (c i), ← smul_eq_mul]
    change K.comp (ContinuousLinearMap.single ℝ (fun _ : I₀ => ℝ) i) (w i) =
      (w i) • (K.comp (ContinuousLinearMap.single ℝ (fun _ : I₀ => ℝ) i)) 1
    rw [← map_smul,smul_eq_mul,mul_one]
  let linear := fun V : I → Lp ℝ 2 μ => ∑ i : I₀,c i • V i
  have hLin (V : I → Lp ℝ 2 μ) : (linear V : Ω → ℝ) =ᵐ[μ] K ∘ f V := by
    refine (Lp.coeFn_finsetSum univ _).trans ?_
    have hSmul : ∀ᵐ ω ∂μ, ∀ i : I₀, (c i • V i) ω = c i*(V i) ω :=
      ae_all_iff.2 (fun i => Lp.coeFn_smul (c i) (V i))
    filter_upwards [hSmul] with ω hω
    rw [Finset.sum_apply]
    change (∑ i : I₀,(c i • V i) ω) = K (f V ω)
    rw [hExp]
    exact Finset.sum_congr rfl (fun i _ => hω i)
  have hZ (n : ℕ) : HasGaussianLaw (linear (X n) : Ω → ℝ) μ :=
    ((hX n).hasGaussianLaw I₀ |>.map K).congr (hLin (X n)).symm
  have hLim : Tendsto (fun n => linear (X n)) atTop (𝓝 (linear Y)) :=
    tendsto_finsetSum univ (fun i _ => (hY i).const_smul (c i))
  have hNormal := (hasGaussianLaw_of_tendsto_L2 μ hZ hLim).congr (hLin Y)
  change IsGaussian (Measure.map K (Measure.map (f Y) μ))
  rw [AEMeasurable.map_map_of_aemeasurable K.continuous.measurable.aemeasurable (hf Y)]
  exact hNormal.isGaussian_map

end DufetelleMath.Probability
