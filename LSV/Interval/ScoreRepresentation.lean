/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ScoreTests
import LSV.GlobalLpWeakDerivative

/-!
# The scalar score as a logarithmic derivative

The duality theorem is applied on the price probability space with
constant density one. The represented derivative is therefore the
score, not the Lebesgue derivative of the density.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ν : ProbabilityMeasure ℝ} {r s E : ℝ}

theorem ScoreBound.represent (h : ScoreBound ν r s E) (hrs : r.HolderConjugate s)
    (hE : 0 ≤ E) :
    ∃ S : ℝ → ℝ, Measurable S ∧ Integrable S (ν : Measure ℝ) ∧
      Integrable (fun x => |S x|^r) (ν : Measure ℝ) ∧
      (∫ x, |S x|^r ∂(ν : Measure ℝ)) ≤ E ∧
      ∀ f : lineTests, (∫ x, S x * f.val x ∂(ν : Measure ℝ)) =
        -(∫ x, LineTest.diff f x ∂(ν : Measure ℝ)) := by
  let m := (ν : Measure ℝ)
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hrs.symm.lt.le⟩
  have hm := LineTest.mem m s
  have hi (f : lineTests) : Integrable (fun x => 1 * LineTest.diff f x) m := by
    simp only [one_mul]
    exact (LineTest.boundedDiff f).integrable m
  have hb (f : lineTests) : |∫ x, 1 * LineTest.diff f x ∂m| ≤
      E^(1/r) * ‖(hm f).toLp f.val‖ := by
    rw [Lp.norm_toLp,MemLp.eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_pos.mpr hrs.symm.pos).ne' ENNReal.ofReal_ne_top (hm f),
      ENNReal.toReal_ofReal hrs.symm.nonneg]
    simp only [Real.norm_eq_abs,one_mul]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _)]
    simpa only [one_div] using h f
  obtain ⟨S,hS,hs,hsi,he,ht⟩ := global_lp_weak_derivative_of_test_bound (μ := m)
    (fun _ => univ) (fun _ => MeasurableSet.univ) monotone_const (iUnion_const univ)
    (fun _ => measure_lt_top _ _) r s hrs (fun _ => 1) lineTests.subtype LineTest.diff
    (fun f => (LineTest.continuous f).measurable) LineTest.bound
    (fun _ => ⟨0,subset_univ _⟩) hm hi _ (Real.rpow_nonneg hE _) hb
  have he' : (E^(1/r))^r = E := by rw [one_div,Real.rpow_inv_rpow hE hrs.ne_zero]
  have hr : 1 ≤ ENNReal.ofReal r := by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hrs.lt.le
  exact ⟨S,hS,hs.integrable hr,hsi,he.trans_eq he',fun f => by simpa only [one_mul] using! ht f⟩


variable {T : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity T Q)

theorem ScoreBound.density_derivative {t : ℝ} (ht : t ∈ Ioc 0 T)
    (h : ScoreBound (Q t) r s E) (hrs : r.HolderConjugate s) (hE : 0 ≤ E) :
    ∃ S : ℝ → ℝ, Integrable (fun x => |S x|^r) (Q t : Measure ℝ) ∧
      (∫ x, |S x|^r ∂(Q t : Measure ℝ)) ≤ E ∧
      (∀ a b, AbsolutelyContinuousOnInterval (fun x => q.q (t,x)) a b) ∧
      ∀ᵐ x ∂volume, HasDerivAt (fun y => q.q (t,y)) (q.q (t,x)*S x) x := by
  obtain ⟨S,_,hi,hi',he,hh⟩ := h.represent hrs hE
  have hm := (q.continuous t ht).measurable
  have hn (x : ℝ) := (q.positive t ht x).le
  have hd : Integrable (fun x => q.q (t,x)*S x) := by
    rw [← q.law t ht,integrable_withDensity_iff_integrable_smul₀'
      hm.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
    simpa only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] using hi
  have hw : SectionDerivative univ (fun x => q.q (t,x)) (fun x => q.q (t,x)*S x) := by
    refine (sectionDerivative_univ_iff _ _).mpr
      ⟨(q.integrable t ht).locallyIntegrable,hd.locallyIntegrable,fun f hf hk => ?_⟩
    have hu := hh ⟨f,hf,hk⟩
    rw [← q.law t ht,integral_withDensity_ofReal _ _ hm.aemeasurable (ae_of_all _ hn),
      integral_withDensity_ofReal _ _ hm.aemeasurable (ae_of_all _ hn)] at hu
    simp only [mul_assoc]
    exact hu
  obtain ⟨F,hF,hac,hD⟩ := hw
  rw [Measure.restrict_univ] at hF hD
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hmem : uIcc (x-1) (x+1) ∈ 𝓝 x := by
      rw [uIcc_of_le (by linarith)]
      exact Icc_mem_nhds (by linarith) (by linarith)
    exact ((hac _ trivial _ trivial).continuousOn x (mem_of_mem_nhds hmem)).continuousAt hmem
  have heq := Measure.eq_of_ae_eq hF hc (q.continuous t ht)
  rw [heq] at hac hD
  exact ⟨S,hi',he,fun a b => hac a trivial b trivial,hD⟩

end
end LSV.Interval
