/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.LpDuality.Global
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Mul

/-! # Representation of Lᵖ functionals on every test -/

open MeasureTheory Set Filter
open scoped Topology ENNReal symmDiff

namespace LSV

/-- A functional on the conjugate Lᵖ space is represented on every Lᵖ test. -/
theorem lpFunctional_exists_power_density_for_all_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (hcover : ⋃ n, A n = univ) (hfin : ∀ n, μ (A n) < ∞)
    (r s : ℝ) (hrs : r.HolderConjugate s) [Fact (1 ≤ ENNReal.ofReal s)]
    (Λ : Lp ℝ (ENNReal.ofReal s) μ →L[ℝ] ℝ) :
    ∃ G : Ω → ℝ, Measurable G ∧ MemLp G (ENNReal.ofReal r) μ ∧
      Integrable (fun z => |G z| ^ r) μ ∧ (∫ z, |G z| ^ r ∂μ) ≤ ‖Λ‖ ^ r ∧
      ∀ (f : Ω → ℝ) (hf : MemLp f (ENNReal.ofReal s) μ),
        Λ (hf.toLp f) = ∫ z, G z * f z ∂μ := by
  obtain ⟨G, hGm, hG, hGi, hGb, hrep⟩ :=
    lpFunctional_exists_power_density_on_cover μ A hA hmono hcover hfin r s hrs Λ
  refine ⟨G, hGm, hG, hGi, hGb, ?_⟩
  let p := ENNReal.ofReal r
  let q := ENNReal.ofReal s
  letI : ENNReal.HolderConjugate p q := hrs.ennrealOfReal
  letI : Fact (1 ≤ p) := ⟨by simpa only [p, ENNReal.ofReal_one] using
    (ENNReal.ofReal_le_ofReal hrs.lt.le)⟩
  let pair : Lp ℝ q μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hG.toLp G)
  have hiPair (f : Lp ℝ q μ) : pair f = ∫ z, (hG.toLp G) z * f z ∂μ := by
    simpa only [pair, ContinuousLinearMap.mul_apply'] using
      (ContinuousLinearMap.lpPairing_eq_integral (μ := μ) (p := p) (q := q)
        (ContinuousLinearMap.mul ℝ ℝ) (hG.toLp G) f)
  have hEq : ∀ f : Lp ℝ q μ, Λ f = pair f := by
    apply Lp.induction (p := q) ENNReal.ofReal_ne_top (fun f => Λ f = pair f)
    · intro c B hB hμB
      let C (n : ℕ) := B ∩ A n
      have hC (n : ℕ) : MeasurableSet (C n) := hB.inter (hA n)
      have hμC (n : ℕ) : μ (C n) ≠ ∞ :=
        ((measure_mono inter_subset_left).trans_lt hμB).ne
      have hrepC (n : ℕ) :
          Λ (indicatorConstLp q (hC n) (hμC n) c) =
            pair (indicatorConstLp q (hC n) (hμC n) c) := by
        let f := (C n).indicator (fun _ => c)
        have hf : MemLp f q μ := (memLp_congr_ae (indicatorConstLp_coeFn (p := q)
          (hs := hC n) (hμs := hμC n) (c := c))).mp (Lp.memLp _)
        have hsub : Function.support f ⊆ A n := by
          intro z hz
          by_contra hza
          apply hz
          exact Set.indicator_of_notMem (fun h => hza h.2) _
        have he : hf.toLp f = indicatorConstLp q (hC n) (hμC n) c :=
          Lp.ext (hf.coeFn_toLp.trans indicatorConstLp_coeFn.symm)
        have heq := hrep f (measurable_const.indicator (hC n))
          ⟨|c|, abs_nonneg _, fun z => by
            by_cases hz : z ∈ C n <;> simp [f, hz]⟩ ⟨n, hsub⟩ hf
        rw [he] at heq
        rw [heq, hiPair]
        apply integral_congr_ae
        filter_upwards [hG.coeFn_toLp, indicatorConstLp_coeFn (p := q)
          (hs := hC n) (hμs := hμC n) (c := c)] with z hz hw
        rw [hz, hw]
      have hdiff (n : ℕ) : C n ∆ B = B \ A n := by
        ext z
        by_cases hz : z ∈ B <;> by_cases hza : z ∈ A n <;> simp [C, Set.mem_symmDiff, hz, hza]
      have hempty : (⋂ n, B \ A n) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hzu : z ∈ ⋃ n, A n := hcover.symm ▸ mem_univ z
        obtain ⟨n, hn⟩ := mem_iUnion.mp hzu
        exact (mem_iInter.mp hz n).2 hn
      have hlimit : Tendsto (fun n => μ (C n ∆ B)) atTop (𝓝 0) := by
        simp_rw [hdiff]
        have h := tendsto_measure_iInter_atTop
          (fun n => (hB.diff (hA n)).nullMeasurableSet)
          (fun _ _ h => sdiff_subset_sdiff_right (hmono h))
          ⟨0, ((measure_mono sdiff_subset).trans_lt hμB).ne⟩
        simpa only [hempty, measure_empty, Function.comp_def] using h
      have ht : Tendsto (fun n => indicatorConstLp q (hC n) (hμC n) c)
          atTop (𝓝 (indicatorConstLp q hB hμB.ne c)) :=
        tendsto_indicatorConstLp_set ENNReal.ofReal_ne_top hlimit
      exact tendsto_nhds_unique ((Λ.continuous.tendsto _).comp ht)
        (((pair.continuous.tendsto _).comp ht).congr' (Eventually.of_forall
          fun n => (hrepC n).symm))
    · intro f g hf hg _ h₁ h₂
      simp only [map_add, h₁, h₂]
    · exact isClosed_eq Λ.continuous pair.continuous
  intro f hf
  rw [hEq, hiPair]
  apply integral_congr_ae
  filter_upwards [hG.coeFn_toLp, hf.coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂]

end LSV
