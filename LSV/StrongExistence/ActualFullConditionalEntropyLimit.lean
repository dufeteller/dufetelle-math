/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ActualFullEntropyDiscreteLimit
import LSV.StrongExistence.ActualEntropyQuadraticLimit

/-! The full initial-boundary conditional entropy inequality of the
actual selected Fourier limit. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace LSV.ClassicalSelectedFiniteDensitySequence.DissipationRepresentative

variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

/-- All full entropy source fields vanish on the zero set of the
limiting density. -/
theorem full_entropy_sources_zero (hg : g.SmoothFactorTimeProfile) :
    ∀ᵐ w ∂μ, L.density w = 0 →
      S.limitEntropyPriceSource L w = 0 ∧ S.limitEntropyFactorSource L w = 0 := by
  filter_upwards [S.entropy_inverse_weights_zero_iff hg L] with w hw hp
  have hc : S.limitCenteredPriceDensity L w = 0 := by
    have hz := hw.1.mpr hp
    change S.limitCenteredPriceDensity L w/g.a (w.1,w.2.1)=0 at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (g.positive_a w.1 w.2.1).ne'
  simp [limitEntropyPriceSource,limitEntropyFactorSource,limitEntropyCovarianceSource,
    limitEntropyReciprocalSource,limitEntropyCalibratedRoot,limitEntropyReciprocalRoot,hp,hc]

/-- The selected Fourier limit satisfies the full conditional entropy
inequality, including the original initial entropy and both unabsorbed
signed products. The same representative works for all time tests. -/
theorem actual_full_conditional_entropy_initial (hg : g.SmoothFactorTimeProfile)
    (β : scalarCompactTests) (hs : tsupport (β : ℝ → ℝ) ⊆ Iio g.T) (hβ : ∀ t ∈ Icc 0 g.T, 0 ≤ β t) :
    -(∫ t, deriv (β : ℝ → ℝ) t*S.limitConditionalEntropy L t ∂activeTimeMeasure g.T)-
      g.initial.conditionalEntropy*β 0+
      (∫ w, β w.1*((r.fullEntropyPriceField w)^2+
        2*g.timeRho w*r.fullEntropyPriceField w*r.fullEntropyFactorField w+
        (r.fullEntropyFactorField w)^2) ∂μ)/2 ≤
      ∫ w, β w.1*(r.fullEntropyPriceField w*S.limitEntropyPriceSource L w+
        r.fullEntropyFactorField w*S.limitEntropyFactorSource L w) ∂μ := by
  let ξ := fun w : ℝ × (ℝ × ℝ) => β w.1
  let E := -(∫ t, deriv (β : ℝ → ℝ) t*S.limitConditionalEntropy L t ∂activeTimeMeasure g.T)-
    g.initial.conditionalEntropy*β 0
  let Eₙ := fun j => -(∫ t, deriv (β : ℝ → ℝ) t*S.entropy (L.index j) t)-
    g.initial.conditionalEntropy*β 0
  let Q := ∫ w, ξ w*((r.fullEntropyPriceField w)^2+
    2*g.timeRho w*r.fullEntropyPriceField w*r.fullEntropyFactorField w+
    (r.fullEntropyFactorField w)^2) ∂μ
  let Qₙ := fun j => ∫ w, ξ w*S.finiteEntropyProduction (L.index j) w ∂μ
  let H := ∫ w, ξ w*(r.fullEntropyPriceField w*S.limitEntropyPriceSource L w+
    r.fullEntropyFactorField w*S.limitEntropyFactorSource L w) ∂μ
  let Hₙ := fun j => ∫ w, ξ w*S.finiteEntropySourcePairing (L.index j) w ∂μ
  change E+Q/2 ≤ H
  obtain ⟨l,hl⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  obtain ⟨U,V,hU,hV,hrep⟩ := r.actual_entropy_signed_weak_limit hg l hl
  obtain ⟨_,_,hq⟩ := r.actual_entropy_quadratic_liminf hg l hl β hβ
  obtain ⟨δ,hδ,hd⟩ := S.actual_full_entropy_discrete_limit hg L β hs hβ
  obtain ⟨B,_,hB⟩ := S.finiteEntropyFields_uniform_L2 hg
  obtain ⟨⟨htn,ht₀,hts⟩,⟨hzn,hz₀,hzs⟩⟩ := S.actual_full_entropy_sources_L2 L hg
  obtain ⟨C,_,hb⟩ := temporal_weight_active_bound g.T g.initial.Lx g.initial.Ly β
  have hξ : AEStronglyMeasurable ξ μ := (β.property.1.continuous.comp continuous_fst).aestronglyMeasurable
  have htp := weak_strong_L2_mul_test_limit hl _ _ U _ ξ
    (fun j => S.finiteEntropyPriceField_memLp (L.index j)) htn (Lp.memLp U) ht₀
    (by simpa only [Lp.toLp_coeFn] using hU) hts B C
    (Eventually.of_forall (fun j => (hB (L.index j)).1)) hξ hb
  have hzp := weak_strong_L2_mul_test_limit hl _ _ V _ ξ
    (fun j => S.finiteEntropyFactorField_memLp (L.index j)) hzn (Lp.memLp V) hz₀
    (by simpa only [Lp.toLp_coeFn] using hV) hzs B C
    (Eventually.of_forall (fun j => (hB (L.index j)).2)) hξ hb
  have pair_integral {A B T Z : ℝ × (ℝ × ℝ) → ℝ}
      (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (hT : MemLp T 2 μ) (hZ : MemLp Z 2 μ) :
      (∫ w, (A w*T w)*ξ w ∂μ)+(∫ w, (B w*Z w)*ξ w ∂μ)=
        ∫ w, ξ w*(A w*T w+B w*Z w) ∂μ := by
    have hai := ((hA.mul (r := 1) hT).integrable (by norm_num)).mul_bdd hξ
      (by simpa only [Real.norm_eq_abs] using hb)
    have hbi := ((hB.mul (r := 1) hZ).integrable (by norm_num)).mul_bdd hξ
      (by simpa only [Real.norm_eq_abs] using hb)
    simp only [Pi.mul_apply] at hai hbi
    rw [← integral_add hai hbi]
    apply integral_congr_ae
    exact ae_of_all _ (fun _ => by ring)
  have he (j : ℕ) :
      (∫ w, (S.finiteEntropyPriceField (L.index j) w*S.finiteEntropyPriceSource (L.index j) w)*ξ w ∂μ)+
      (∫ w, (S.finiteEntropyFactorField (L.index j) w*S.finiteEntropyFactorSource (L.index j) w)*ξ w ∂μ) = Hₙ j :=
    pair_integral (S.finiteEntropyPriceField_memLp _) (S.finiteEntropyFactorField_memLp _) (htn j) (hzn j)
  have hz :
      (∫ w, (U w*S.limitEntropyPriceSource L w)*ξ w ∂μ)+
      (∫ w, (V w*S.limitEntropyFactorSource L w)*ξ w ∂μ)=H := by
    rw [pair_integral (Lp.memLp U) (Lp.memLp V) ht₀ hz₀]
    apply integral_congr_ae
    filter_upwards [hrep,full_entropy_sources_zero (S := S) (L := L) hg] with w hw hzero
    by_cases h : L.density w=0
    · obtain ⟨hT,hZ⟩ := hzero h
      simp only [hT,hZ,mul_zero,add_zero]
    · have h' : w ∈ {z | L.density z ≠ 0} := h
      rw [hw.1,hw.2,Set.indicator_of_mem h',Set.indicator_of_mem h']
  have hs' : Tendsto Hₙ l (𝓝 H) := by
    have hsum := htp.add hzp
    simpa only [he,hz] using hsum
  have hEn : Tendsto Eₙ l (𝓝 E) := (S.actual_entropy_initial_time_test_limit L β).mono_left hl
  have hHδ : Tendsto (fun j => Hₙ j+δ j) l (𝓝 H) := by
    simpa only [add_zero] using hs'.add (hδ.mono_left hl)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hf : Tendsto (fun j => Eₙ j+Q/2-ε) l (𝓝 (E+Q/2-ε)) :=
    (hEn.add_const _).sub_const _
  have hb' : (E+Q/2-ε) ≤ H := by
    apply le_of_tendsto_of_tendsto hf hHδ
    filter_upwards [hq (2*ε) (by linarith)] with j hj
    have hj' : Q-2*ε ≤ Qₙ j := hj
    have hd' : Eₙ j+Qₙ j/2 ≤ Hₙ j+δ j := hd j
    linarith only [hj',hd']
  linarith only [hb']

end LSV.ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
