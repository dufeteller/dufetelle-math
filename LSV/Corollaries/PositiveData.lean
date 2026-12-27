/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.Costs

/-!
# Positive coefficients, local Feller index and initial moments
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

def gStar (γ ω : ℝ) := max 1 (γ+ω)

/-- Uniform lower limit at the boundary, expressed with strict sublevels.
No lower bound for the drift away from zero is implicit in this definition. -/
def LocalFeller (d : Model) (s : Point → ℝ) (ν : ℝ) : Prop :=
  ∀ r : ℝ, r < ν → ∃ δ : ℝ, 0 < δ ∧
    ∀ w ∈ d.domain, w.2.2 < δ → r * s w ^ 2 ≤ 2 * d.b w

structure PositiveProfile {d : Model} {s : Point → ℝ} (J : Sections d s)
    (ν γ ω : ℝ) where
  half : d.I = Ioi 0
  ms : Measurable s
  diffusion : ∀ w ∈ d.domain, d.eta w = s w * √w.2.2
  gamma : 0 ≤ γ
  omega : 0 ≤ ω
  strict : gStar γ ω < ν
  feller : LocalFeller d s ν
  C : ℝ
  c : ℝ
  Cpos : 0 < C
  cpos : 0 < c
  m : ℝ
  lam : ℝ
  e : ℝ
  u : ℝ
  v : ℝ
  m0 : 0 ≤ m
  lam0 : 0 ≤ lam
  e0 : 0 ≤ e
  u0 : 0 ≤ u
  v0 : 0 ≤ v
  drift : ∀ w ∈ d.domain, d.b w ≤ C*(1+w.2.2)
  absolute : ∀ w ∈ d.domain, |d.b w| ≤ C*(1+w.2.2^m)
  lower : ∀ w ∈ d.domain, c / (1+w.2.2)^lam ≤ s w
  upper : ∀ w ∈ d.domain, s w ≤ C * √(1+w.2.2)
  minorant : ∀ w ∈ d.domain,
    c * min 1 (w.2.2^γ) / (1+w.2.2)^u ≤ d.V w
  majorant : ∀ w ∈ d.domain,
    d.V w ≤ C*(1+w.2.2^v+w.2.2^(-ω))
  derivatives : ∀ᵐ w ∂volume.restrict d.domain,
    |J.l w| ≤ C ∧ |w.2.2*J.sy w| ≤ C*(1+w.2.2^e) ∧
    |w.2.2*J.ry w| ≤ C*(1+w.2.2^e) ∧ |w.2.2*J.ly w| ≤ C*(1+w.2.2^e)

/-- Positive integer moments suffice for all positive real powers.
No critical inverse moment and no assumption on dependence are made. -/
structure PositiveInitial (μ : ProbabilityMeasure (ℝ × ℝ)) (ν : ℝ) : Prop where
  support : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 < w.2
  price : Integrable (fun w => exp w.1) (μ : Measure (ℝ × ℝ))
  powers : ∀ n : ℕ, 0 < n → Integrable (fun w => w.2^n) (μ : Measure (ℝ × ℝ))
  inverse : ∀ p : ℝ, 0 < p → p < ν-1 →
    Integrable (fun w => w.2^(-p)) (μ : Measure (ℝ × ℝ))

theorem PositiveInitial.moment {μ : ProbabilityMeasure (ℝ × ℝ)} {ν q : ℝ}
    (H : PositiveInitial μ ν) (hq : 0 ≤ q) :
    Integrable (fun w => w.2^q) (μ : Measure (ℝ × ℝ)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt q
  have hn' : 0 < n := by exact_mod_cast hq.trans_lt hn
  apply ((integrable_const (1:ℝ)).add (H.powers n hn')).mono'
    (by fun_prop)
  filter_upwards [H.support] with w hw
  change ‖w.2^q‖ ≤ 1 + w.2^n
  rw [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hw _)]
  rcases le_total w.2 1 with hy|hy
  · exact (Real.rpow_le_one hw.le hy hq).trans (le_add_of_nonneg_right (pow_nonneg hw.le _))
  · rw [← Real.rpow_natCast]
    exact (rpow_le_rpow_of_exponent_le hy hn.le).trans (le_add_of_nonneg_left zero_le_one)

namespace PositiveProfile
variable {d : Model} {s : Point → ℝ} {J : Sections d s} {ν γ ω : ℝ}
  (H : PositiveProfile J ν γ ω)

def jet := J.positive H.ms H.half H.diffusion

include H

theorem one_lt : 1 < ν := (le_max_left 1 (γ+ω)).trans_lt H.strict

theorem ypos {w : Point} (hw : w ∈ d.domain) : 0 < w.2.2 := by
  have h := hw.2
  rw [H.half] at h
  exact h

theorem spos {w : Point} (hw : w ∈ d.domain) : 0 < s w := by
  have := H.ypos hw
  exact lt_of_lt_of_le (div_pos H.cpos (by positivity)) (H.lower w hw)

theorem noise_bound {w : Point} (hw : w ∈ d.domain) :
    s w ^ 2 ≤ H.C^2 * (1+w.2.2) := by
  have h := pow_le_pow_left₀ (H.spos hw).le (H.upper _ hw) 2
  rwa [mul_pow,sq_sqrt (by linarith [H.ypos hw] : 0 ≤ 1+w.2.2)] at h

theorem noise_floor {w : Point} (hw : w ∈ d.domain) (hy : w.2.2 ≤ 1) :
    H.c / 2^H.lam ≤ s w := by
  have := H.ypos hw
  exact (div_le_div_of_nonneg_left H.cpos.le (by positivity)
    (rpow_le_rpow (by positivity) (by linarith : 1+w.2.2 ≤ 2) H.lam0)).trans (H.lower _ hw)

theorem drift_local {w : Point} (hw : w ∈ d.domain) (hy : w.2.2 ≤ 1) :
    |d.b w| ≤ 2*H.C := by
  have h := Real.rpow_le_one (H.ypos hw).le hy H.m0
  apply (H.absolute w hw).trans
  nlinarith [mul_le_mul_of_nonneg_left h H.Cpos.le]

end PositiveProfile

end
end LSV.Interval.Corollaries
