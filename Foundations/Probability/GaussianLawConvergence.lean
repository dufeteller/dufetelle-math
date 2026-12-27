/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! Gaussian limits in probability and mean square. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology InnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- A probability limit of real Gaussian variables with convergent means
and variances has the Gaussian law of the limiting parameters. -/
theorem hasLaw_gaussianReal_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {m : ℕ → ℝ} {v : ℕ → ℝ≥0} {m₀ : ℝ} {v₀ : ℝ≥0}
    (hX : ∀ n, HasLaw (X n) (gaussianReal (m n) (v n)) μ) (hY : AEMeasurable Y μ)
    (hL : TendstoInMeasure μ X atTop Y) (hm : Tendsto m atTop (𝓝 m₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    HasLaw Y (gaussianReal m₀ v₀) μ := by
  refine ⟨hY,?_⟩
  have hP : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  apply Measure.ext_of_charFun
  funext t
  have hd := hL.tendstoInDistribution_of_aemeasurable (fun n => (hX n).aemeasurable) hY
  have hc := hd.tendsto_charFun t
  have hp : (fun n => charFun (μ.map (X n)) t) =
      fun n => charFun (gaussianReal (m n) (v n)) t := funext (fun n => by rw [(hX n).map_eq])
  rw [hp] at hc
  have hC : Continuous (fun x : ℝ × ℝ≥0 => charFun (gaussianReal x.1 x.2) t) := by
    simp_rw [charFun_gaussianReal]
    fun_prop
  have hL' := hC.continuousAt (x := (m₀,v₀))
  exact tendsto_nhds_unique hc (hL'.tendsto.comp (hm.prodMk_nhds hv))


/-- The set of square-integrable real Gaussian random variables is closed
under quadratic-mean convergence. -/
theorem hasGaussianLaw_of_tendsto_L2
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Lp ℝ 2 μ} {Y : Lp ℝ 2 μ} (hX : ∀ n, HasGaussianLaw (X n : Ω → ℝ) μ)
    (hL : Tendsto X atTop (𝓝 Y)) : HasGaussianLaw (Y : Ω → ℝ) μ := by
  let E := Lp ℝ 2 μ
  let one : E := (memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp (fun _ => 1)
  have heOne : (one : Ω → ℝ) =ᵐ[μ] fun _ => 1 := MemLp.coeFn_toLp _
  let mean := fun x : E => ∫ ω,x ω ∂μ
  have hMean (x : E) : mean x = ⟪one,x⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [heOne] with ω hω
    rw [hω,Real.inner_apply,one_mul]
  have hM : Continuous mean := by
    rw [show mean = (fun x : E => ⟪one,x⟫_ℝ) from funext hMean]
    exact continuous_const.inner continuous_id
  have hSq (x : E) : (∫ ω,(x ω)^2 ∂μ) = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ (fun ω => by
      change (x ω)^2 = ⟪x ω,x ω⟫_ℝ
      rw [Real.inner_apply,pow_two])
  let v := fun x : E => Real.toNNReal (Var[(x : Ω → ℝ);μ])
  have hV : Continuous v := by
    have he (x : E) : v x = Real.toNNReal (‖x‖^2-(mean x)^2) := by
      dsimp only [v]
      rw [variance_eq_sub (Lp.memLp x)]
      change ((∫ ω,(x ω)^2 ∂μ)-(mean x)^2).toNNReal = _
      rw [hSq]
    rw [show v = _ from funext he]
    exact continuous_real_toNNReal.comp ((continuous_norm.pow 2).sub (hM.pow 2))
  have hLaws (n : ℕ) : HasLaw (X n : Ω → ℝ) (gaussianReal (mean (X n)) (v (X n))) μ :=
    ⟨(hX n).aemeasurable,(hX n).map_eq_gaussianReal⟩
  exact (hasLaw_gaussianReal_of_tendstoInMeasure μ hLaws (Lp.aestronglyMeasurable Y).aemeasurable
    (tendstoInMeasure_of_tendsto_Lp hL) (hM.continuousAt.tendsto.comp hL)
    (hV.continuousAt.tendsto.comp hL)).hasGaussianLaw


end DufetelleMath.Probability
