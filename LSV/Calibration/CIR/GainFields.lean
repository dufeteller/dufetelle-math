/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainJoin

/-!
# Simultaneous Lᵐ control of the differentiated and residual price fluxes
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic hiding kernel
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

open Fisher (kernel kernel_smooth kernel_compact kernel_support kernel_mass kernel_integrable)

open LSV.Interval (PriceDensity SectionDerivative)
open Fisher (smoothed times plane Section convolution_integrable)
variable {D : V5.Data} (H : V5.Target D) (P : PriceDensity D.T Q) (hQ : PriceEquation D.a D.T Q)

open Flux (radius radius_pos radius_le radius_limit)
open V5 (scoreCost measurable_scoreCost)
variable {n j : ℕ} {τ : ℝ}

variable {J : Field} {A : ℝ≥0∞}

variable {g : Field} {m : ℕ}

open Flux (line cost)
variable {W V : ℕ → Field}



structure Smoothed (T : ℝ) (Q : ℝ → ProbabilityMeasure ℝ) (q J : Field) (s : ℝ)
    (m : ℕ) (B : ℝ) where
  W : ℕ → Field
  V : ℕ → Field
  mw : ∀ n, Measurable (W n)
  mv : ∀ n, Measurable (V n)
  derivative : ∀ n, ∀ᵐ t ∂times T, SectionDerivative univ
    (fun x => q (t,x)*W n (t,x)) (fun x => q (t,x)*V n (t,x))
  residual : ∀ n, Whole T Q m B (err J s W n)
  slope : ∀ n, Whole T Q m B (dx s V n)

def ceiling (T M s d : ℝ) (m : ℕ) :=
  max (total T ((2*√T)^(m:ℝ)*M)) (total T ((2*(factor s d)⁻¹)^(m:ℝ)*M))

theorem Whole.weaken (h : Whole T Q m B f) (hB : B ≤ C) : Whole T Q m C f :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans hB⟩

include H hQ in
theorem joint_control (hs : 0 < s) (hd : 0 < d) (hM : 0 < M)
    (h : PairBounds D.T (m:ℝ) s d M Q P.q (Score.J D P)) :
    Nonempty (Smoothed D.T Q P.q (Score.J D P) s m (ceiling D.T M s d m)) := by
  let J := Score.J D P
  have hj := Score.measurable P
  obtain ⟨u,hu⟩ := partition D.T_pos
  let W := patch D.T u (approx Q P.q J d)
  let V := patch D.T u (diff Q P.q J d)
  have he (j : ℕ) (t : ℝ) (ht : t ∈ interval D.T j) : t ∈ Ioc 0 D.T :=
    ⟨(edge_pos D.T_pos j).trans ht.1,ht.2.trans (edge_le D.T_pos j)⟩
  have hw (n : ℕ) : Measurable (W n) :=
    patch_meas D.T_pos hu fun j => (smooth_meas hQ.1 hj _).1.div P.measurable
  have hv (n : ℕ) : Measurable (V n) :=
    patch_meas D.T_pos hu fun j => (smooth_meas hQ.1 hj _).2.div P.measurable
  have hh (n j : ℕ) := h.fields P hQ.1 hj hs hd hM (edge_pos D.T_pos j) (edge_le D.T_pos j) n
  refine ⟨W,V,hw,hv,?_,?_,?_⟩
  · intro n
    filter_upwards [Fisher.sections H P hQ] with t ht
    have hh' (x : ℝ) := (P.positive t ht.good.1 x).ne'
    have hc : 0 < u t := by
      have ha := ht.good.1
      rw [cover D.T_pos] at ha
      obtain ⟨j,hj'⟩ := mem_iUnion.mp ha
      rw [hu j _ hj']
      exact edge_pos D.T_pos _
    simp only [W,V,patch,ht.good.1,ite_true,approx,diff,mul_div_cancel₀ _ (hh' _)]
    exact smooth_pair H P ht (width_pos hd hc n)
  · intro n
    refine (whole D.T_pos (f := err J s W n) ((hj.sub (hw n)).div_const _)
      ?_ (fun j => (hh n j).1)).weaken (le_max_left _ _)
    intro j t ht x
    simp only [err,W,patch,he j t ht,ite_true,hu j t ht,J]
  intro n
  refine (whole D.T_pos (f := dx s V n) ((hv n).div_const _)
    ?_ (fun j => (hh n j).2)).weaken (le_max_right _ _)
  intro j t ht x
  simp only [dx,V,patch,he j t ht,ite_true,hu j t ht,J]

/-- Lemma 3 on dyadic price scales, with constants shared across the full
family of coefficients having the same ellipticity and Hölder bounds. -/
theorem lemma_three (A : Elliptic f T) (ht₀ : 0 < T) (hL : 0 ≤ L)
    (hs : s ∈ Ioo (0:ℝ) 1) (hm : 1 < (m:ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ {D : V5.Data} (H : V5.Target D), Compatible A H →
      (∀ᵐ t ∂volume.restrict (Ioc 0 D.T), SmoothDate D.a s L t) →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ} (P : PriceDensity D.T Q), PriceEquation D.a D.T Q →
        Nonempty (Smoothed D.T Q P.q (Score.J D P) s m B) := by
  obtain ⟨d,M,hd,hM,h⟩ := uniform_pair_bounds A ht₀ hL hs hm
  let C := ceiling T M s d m
  refine ⟨|C|+1,by positivity,?_⟩
  intro D H hc hh Q P hQ
  obtain ⟨G⟩ := joint_control H P hQ hs.1 hd hM (h H hc hh P hQ)
  have he : ceiling D.T M s d m ≤ |C|+1 := by rw [hc.1];exact (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨G.W,G.V,G.mw,G.mv,G.derivative,fun n => (G.residual n).weaken he,
    fun n => (G.slope n).weaken he⟩

end Morrey
end
end LSV.Calibration.CIR
