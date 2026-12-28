/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr


/-! # A three-level obstruction to common quadratic flux energies

All witnesses are interior points of the probability simplex. The
calibration map is the exact normalized tilt, not its derivative.
See docs/THREE_LEVEL.md for scope and the smooth realization. -/

set_option autoImplicit false
namespace LSV.Calibration.Comparison.ThreeLevel
noncomputable section

/-- Raw positive weights, before probability normalization. -/
structure Weights where
  low : ℝ
  mid : ℝ
  high : ℝ

def Weights.mass (p : Weights) := p.low + p.mid + p.high
def Weights.moment (p : Weights) := p.low + 9*p.mid + 81*p.high
def Weights.interior (p : Weights) : Prop := 0 < p.low ∧ 0 < p.mid ∧ 0 < p.high

def Weights.prob (p : Weights) : ℝ × ℝ :=
  (p.low / p.mass, p.high / p.mass)

def Weights.tilt (p : Weights) : ℝ × ℝ :=
  (p.low / p.moment, 81*p.high / p.moment)

/-- Coordinates in the zero-mass plane are the low and high components. -/
def pair (A B C : ℝ) (p q : Weights) : ℝ :=
  let v := p.prob - q.prob
  let z := p.tilt - q.tilt
  A*v.1*z.1 + B*(v.1*z.2 + v.2*z.1) + C*v.2*z.2

def p₁ : Weights := ⟨62453,6,2⟩
def q₁ : Weights := ⟨62451,9,1⟩
def p₂ : Weights := ⟨79,10,772⟩
def q₂ : Weights := ⟨81,9,771⟩
def p₃ : Weights := ⟨72,6947,2⟩
def q₃ : Weights := ⟨81,6939,1⟩

theorem interior_pairs :
    p₁.interior ∧ q₁.interior ∧ p₂.interior ∧ q₂.interior ∧
    p₃.interior ∧ q₃.interior := by
  norm_num [Weights.interior,p₁,q₁,p₂,q₂,p₃,q₃]

/-- The off-diagonal entry cancels without a bound on its size. -/
theorem certificate (A B C : ℝ) :
    63*773*62461*62669*pair A B C p₁ q₁ +
    1080*773*861*62701*pair A B C p₂ q₂ +
    26*773*7021*62757*pair A B C p₃ q₃ =
      -54306*A - 88515*C := by
  norm_num [pair,Weights.prob,Weights.tilt,Weights.mass,Weights.moment,
    p₁,q₁,p₂,q₂,p₃,q₃]
  ring

theorem negative_pair {A C : ℝ} (ha : 0 < A) (hc : 0 < C) (B : ℝ) :
    pair A B C p₁ q₁ < 0 ∨ pair A B C p₂ q₂ < 0 ∨ pair A B C p₃ q₃ < 0 := by
  by_contra! h
  linarith only [certificate A B C, ha,hc,h.1,h.2.1,h.2.2]

theorem no_common_metric :
    ¬ ∃ A B C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ p q : Weights, p.interior → q.interior → 0 ≤ pair A B C p q := by
  rintro ⟨A,B,C,ha,hc,h⟩
  obtain ⟨a,b,c,d,e,f⟩ := interior_pairs
  rcases negative_pair ha hc B with hl|hm|hh
  · exact hl.not_ge (h _ _ a b)
  · exact hm.not_ge (h _ _ c d)
  · exact hh.not_ge (h _ _ e f)

def chord (p q : Weights) (t : ℝ) : Weights :=
  ⟨q.low+t*(p.low-q.low),q.mid+t*(p.mid-q.mid),q.high+t*(p.high-q.high)⟩

private theorem component {a b d e t : ℝ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < e+t*(d-e)) :
    (b+t*(a-b))/(e+t*(d-e))-b/e =
      t*d/(e+t*(d-e))*(a/d-b/e) := by
  field_simp
  ring

/-- Along a chord, sign is preserved for either sign of the perturbation. -/
theorem chord_pair {p q : Weights} (hm : p.mass = q.mass)
    (hp : 0 < p.moment) (hq : 0 < q.moment) {t : ℝ}
    (ht : 0 < (chord p q t).moment) (A B C : ℝ) :
    pair A B C (chord p q t) q =
      t^2*p.moment/(chord p q t).moment*pair A B C p q := by
  have hd : (chord p q t).moment = q.moment+t*(p.moment-q.moment) := by
    unfold Weights.moment chord
    ring
  have hs : (chord p q t).mass = q.mass := by
    unfold Weights.mass chord at *
    linarith [congrArg (fun x : ℝ => t*x) hm]
  rw [hd] at ht
  have hl := component (a := p.low) (b := q.low) hp hq ht
  have hh := component (a := 81*p.high) (b := 81*q.high) hp hq ht
  have hu : 81*(chord p q t).high = 81*q.high+t*(81*p.high-81*q.high) := by
    unfold chord
    ring
  simp only [pair,Weights.prob,Weights.tilt,Prod.fst_sub,Prod.snd_sub,hs,hm,hu,hd]
  rw [hh]
  change (chord p q t).low / _ - _ = _ at hl
  rw [hl]
  unfold chord
  ring

end

end LSV.Calibration.Comparison.ThreeLevel
