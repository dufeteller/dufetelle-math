/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.Envelope

/-!
# One series for all subcritical powers and the prescribed initial law
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

namespace Powers
variable {d : Model} {ν γ ω : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)}

def q (ν : ℝ) (n : ℕ) := ν+2+n
def p (ν : ℝ) (n : ℕ) := ν-1-(ν-1)/(n+2)
def r (ν : ℝ) := p ν 0 / 2

theorem q_ge (h : 1 < ν) (n : ℕ) : 2 ≤ q ν n := by
  unfold q
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem p_lt (h : 1 < ν) (n : ℕ) : p ν n < ν-1 :=
  sub_lt_self _ (div_pos (by linarith) (by positivity))

theorem p_pos (h : 1 < ν) (n : ℕ) : 0 < p ν n := by
  apply sub_pos.mpr
  exact div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem cofinal {u : ℝ} (hu : u < ν) : ∃ n : ℕ, u < p ν n + 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((ν-1)/(ν-u))
  have hi : (ν-1)/((n:ℝ)+2) < ν-u := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ (by linarith : 0 < ν-u)).mp (by linarith)
  exact ⟨n,by unfold p; linarith⟩

/-- Each term is normalized twice, in the common envelope and in the
initial law. The time bound on an open interval includes both endpoints. -/
structure Term (d : Model) (μ : ProbabilityMeasure (ℝ × ℝ)) (ν : ℝ) (n : ℕ) where
  C : ℝ
  c : ℝ
  a : ℝ
  posC : 0 < C
  posc : 0 < c
  posa : 0 < a
  action : ∀ w ∈ d.domain,
    d.b w*W₁ (q ν n) (p ν n) w.2.2 + d.eta w^2/2*W₂ (q ν n) (p ν n) w.2.2 +
      c*loss (p ν n) w.2.2 ≤ C*W (q ν n) (p ν n) w.2.2
  small : ∀ t : ℝ, -1 < t → ∀ y : ℝ, 0 < y →
    a*exp (-C*t)*total (q ν n) (p ν n) C c y ≤ (1/2)^n * L (r ν) y
  init : a * (∫ w, ‖W (q ν n) (p ν n) w.2‖ ∂(μ : Measure (ℝ × ℝ))) ≤ (1/2)^n

theorem makeTerm {s : Point → ℝ} {J : Sections d s} (H : PositiveProfile J ν γ ω)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) : Nonempty (Term d μ ν n) := by
  have hn := H.one_lt
  have hk := p_lt hn n
  have hq := q_ge hn n
  obtain ⟨C,c,hC,hc,h⟩ := H.combined hq (p_pos hn n)
    (by unfold q; linarith [Nat.cast_nonneg (α := ℝ) n]) hk
  obtain ⟨K,hK,hL⟩ := total_bound (show 0 < r ν from half_pos (p_pos hn 0)) (q ν n) (p ν n) C c
  let M := ∫ w, ‖W (q ν n) (p ν n) w.2‖ ∂(μ : Measure (ℝ × ℝ))
  have hm : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  let D := exp C*K+M
  have hd : 0 < D := by unfold D; positivity
  let a := (1/2)^n / D
  have ha : 0 < a := by unfold a; positivity
  have he : a * D = (1/2)^n := div_mul_cancel₀ _ hd.ne'
  refine ⟨⟨C,c,a,hC,hc,ha,h,?_,?_⟩⟩
  · intro t ht y hy
    have hl := (le_abs_self _).trans (hL y hy)
    have hex := exp_le_exp.mpr (by nlinarith : -C*t ≤ C)
    have hpos : 0 < L (r ν) y := exp_pos _
    calc
      _ ≤ a*exp (-C*t)*(K*L (r ν) y) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ a*exp C*(K*L (r ν) y) := by gcongr
      _ = a*(exp C*K)*L (r ν) y := by ring
      _ ≤ a*D*L (r ν) y := by unfold D; gcongr; exact le_add_of_nonneg_right hm
      _ = _ := by rw [he]
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_pos (exp_pos C) hK).le) ha.le).trans he.le

structure Series (d : Model) (μ : ProbabilityMeasure (ℝ × ℝ)) (ν : ℝ) where
  half : d.I = Ioi 0
  index : 1 < ν
  initial : PositiveInitial μ ν
  term : ∀ n : ℕ, Term d μ ν n

def build {s : Point → ℝ} {J : Sections d s} (H : PositiveProfile J ν γ ω)
    (hμ : PositiveInitial μ ν) : Series d μ ν :=
  ⟨H.half,H.one_lt,hμ,fun n => Classical.choice (makeTerm H μ n)⟩

end Powers

end
end LSV.Interval.Corollaries
