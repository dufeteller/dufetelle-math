/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FirstExtraction

/-!
# Identification of both marginals after initial truncation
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

namespace Narrow
variable {F : ∀ n, Step D P μ n} (L : Narrow F)


open HestonPreparation

theorem price (ht : t ∈ Icc 0 D.T) :
    (L.law t).map Prod.fst = (D.target P).prices μ t := by
  have he := (ProbabilityMeasure.continuous_map (f := Prod.fst) continuous_fst).continuousAt.tendsto.comp
    (L.narrow t ht)
  simp only [Function.comp_def,Step.common_price _ ht] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

theorem factor_test {ν : ℕ → ProbabilityMeasure (ℝ × ℝ)} (h : Tendsto ν atTop (𝓝 μ))
    (hm : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hn : ∀ n, ∀ᵐ z ∂(ν n : Measure (ℝ × ℝ)), 0 ≤ z.2)
    {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ) (hb : ∀ y, 0 ≤ y → ‖f y‖ ≤ C) :
    Tendsto (fun n => ∫ y, f y ∂Step.marginal (ν n)) atTop (𝓝 (∫ y, f y ∂Step.marginal μ)) := by
  let g := BoundedContinuousFunction.ofNormedAddCommGroup (fun z : ℝ × ℝ => f (max 0 z.2))
    (hf.comp (continuous_const.max continuous_snd)) C (fun _ => hb _ (le_max_left ..))
  have he (m : ProbabilityMeasure (ℝ × ℝ)) (h : ∀ᵐ z ∂(m : Measure (ℝ × ℝ)), 0 ≤ z.2) :
      (∫ z, g z ∂(m : Measure (ℝ × ℝ))) = ∫ y, f y ∂Step.marginal m := by
    rw [Step.marginal,integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [h] with z hz
    exact congrArg f (max_eq_right hz)
  simp_rw [← he μ hm,← fun n => he (ν n) (hn n)]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h g

theorem closed_transition (ht : t ∈ Ioc 0 D.T) {σ : ℕ → ℕ} {a : ProbabilityMeasure (ℝ × ℝ)}
    (hn : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (ha : ∀ᵐ z ∂(a : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hσ : Tendsto σ atTop atTop)
    (he : Tendsto (fun n => (F (σ n)).law t) atTop (𝓝 a)) :
    Transition P.ν (P.c t) (P.d t) (Step.marginal μ) (Step.marginal a) := by
  have hs := (F 0).transition ht
  have hc := hs.scale
  have hd := hs.decay
  refine ⟨P.positive,hc,hd,Step.marginal_nonneg hn,Step.marginal_nonneg ha,?_⟩
  intro s h
  have h₁ := factor_test he ha
    (fun n => (F (σ n)).h.lives t) (f := fun y => exp (-(y*s))) (by fun_prop) 1
    (by
      intro y hy
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hy h.le)))
  have h₂ := factor_test ((initial_limit μ).comp hσ) hn
    (fun n => (initial_support (σ n) hn).mono (fun _ hz => hz.1))
    (f := fun y => laplaceKernel (P.c t) (y*P.d t) P.ν s)
    (by unfold laplaceKernel; fun_prop (disch := positivity)) ((1+P.c t*s)^(-P.ν)) (by
      intro y hy
      unfold laplaceKernel
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
        (neg_nonpos.mpr (by positivity))))
  exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun n =>
    (((F (σ n)).transition ht).transform s h).symm))

include L in
theorem initial_nonnegative : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2 := by
  have hn := L.lives 0
  rwa [L.start] at hn

theorem transition (ht : t ∈ Ioc 0 D.T) :
    Transition P.ν (P.c t) (P.d t) (Step.marginal μ) (Step.marginal (L.law t)) :=
  closed_transition (F := F) ht L.initial_nonnegative (L.lives t) L.strict.tendsto_atTop
    (L.narrow t ⟨ht.1.le,ht.2⟩)

theorem positive (ht : t ∈ Ioc 0 D.T) :
    ∀ᵐ z ∂(L.law t : Measure (ℝ × ℝ)), 0 < z.2 :=
  (ae_map_iff measurable_snd.aemeasurable (by measurability)).mp (L.transition ht).positive


end Narrow

end FirstMoment

end
end LSV.Calibration.CIR
