import Foundations.Analysis.ContractiveRecurrence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Termination bounds for preconditioned iteration at increasing precision. -/

open Filter
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A nonnegative contractive error recurrence converges under
vanishing additive errors, regardless of their rate of decay. -/
theorem tendsto_zero_of_contractive_error (d ε : ℕ → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1) (hd : ∀ n, 0 ≤ d n)
    (hStep : ∀ n, d (n+1) ≤ γ*d n+ε n)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun x hx => Eventually.of_forall (fun n => hx.trans_le (hd n)),?_⟩
  intro b hb
  have hη : 0 < (1-γ)*(b/2) := mul_pos (sub_pos.mpr hγ) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 hε).2 _ hη)
  have hdecay (n : ℕ) : d (n+N) ≤ γ^n*d N+b/2 := by
    induction n with
    | zero => simpa only [zero_add,pow_zero,one_mul] using le_add_of_nonneg_right (by positivity : 0 ≤ b/2)
    | succ n ih =>
      have h := (hStep (n+N)).trans (add_le_add
        (mul_le_mul_of_nonneg_left ih hγ₀) (hN (n+N) (Nat.le_add_left _ _)).le)
      rw [show n.succ+N = n+N+1 by omega, pow_succ]
      nlinarith only [h]
  have hGeo : Tendsto (fun n : ℕ => γ^n*d N) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ).mul_const (d N)
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((tendsto_order.1 hGeo).2 (b/2) (by positivity))
  apply eventually_atTop.2
  refine ⟨K+N, fun n hn => ?_⟩
  have hKN : K ≤ n-N := by omega
  have he := hdecay (n-N)
  rw [Nat.sub_add_cancel (by omega : N ≤ n)] at he
  linarith only [he,hK (n-N) hKN]

/-- The numerically stable expression for the smaller root of the
inclusion inequality also covers zero derivative variation. -/
theorem quadratic_contracting_radius {Λ e : ℝ} (he : 0 ≤ e)
    (h : 2*Λ*e < 1) :
    let r := 2*e/(1+Real.sqrt (1-2*Λ*e))
    0 ≤ r ∧ e+Λ*r^2/2 = r ∧ Λ*r < 1 := by
  intro r
  let s := Real.sqrt (1-2*Λ*e)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith only [h])
  have hs₂ : s^2 = 1-2*Λ*e := Real.sq_sqrt (by linarith only [h])
  have h1s : 0 < 1+s := by positivity
  change 0 ≤ 2*e/(1+s) ∧ e+Λ*(2*e/(1+s))^2/2 = 2*e/(1+s) ∧ Λ*(2*e/(1+s)) < 1
  refine ⟨by positivity,?_,?_⟩
  · field_simp [h1s.ne']
    linear_combination e*hs₂
  · have hs' : 0 < s^2 + s := by positivity
    rw [← mul_div_assoc,div_lt_iff₀ h1s]
    nlinarith only [hs₂,hs']
end DufetelleMath.Analysis
