/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Local multiscale comparison for transition densities (Lemma 1)

Use a geometric sequence of backward times with ratio 1/8. We propagate
a Gaussian upper envelope relative to the value at a fixed observation
point. This permits one-dimensional integration at every step.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LSV.Calibration.V5
noncomputable section

/-- Only composition, boundedness on the strip, and the two bounds (19)
enter here. The kernel arguments are arrival time, arrival point, departure
time and departure point. -/
structure GaussianFlow (v : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ) (c C B : ℝ) : Prop where
  lower_pos : 0 < c
  upper_pos : 0 < C
  bound_pos : 0 < B
  values : ∀ t ∈ Icc (1/4 : ℝ) 3, ∀ y, v t y ∈ Ioc 0 B
  compose : ∀ t ∈ Icc (1/4 : ℝ) 3, ∀ s ∈ Ioc t 3, ∀ x,
    Integrable (fun y => K s x t y * v t y) ∧ (∫ y, K s x t y * v t y) = v s x
  bounds : ∀ t ∈ Icc (1/4 : ℝ) 3, ∀ s ∈ Ioc t 3, ∀ x y,
    c / sqrt (s-t) * exp (-C * (y-x)^2 / (s-t)) ≤ K s x t y ∧
    K s x t y ≤ C / sqrt (s-t) * exp (-c * (y-x)^2 / (s-t))

structure GaussianWindow (v : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ) (c C B T : ℝ) : Prop where
  lower_pos : 0 < c
  upper_pos : 0 < C
  bound_pos : 0 < B
  values : ∀ t ∈ Icc (1/4 : ℝ) T, ∀ y, v t y ∈ Ioc 0 B
  compose : ∀ t ∈ Icc (1/4 : ℝ) T, ∀ s ∈ Ioc t T, ∀ x,
    Integrable (fun y => K s x t y * v t y) ∧ (∫ y, K s x t y * v t y) = v s x
  bounds : ∀ t ∈ Icc (1/4 : ℝ) T, ∀ s ∈ Ioc t T, ∀ x y,
    c / sqrt (s-t) * exp (-C * (y-x)^2 / (s-t)) ≤ K s x t y ∧
    K s x t y ≤ C / sqrt (s-t) * exp (-c * (y-x)^2 / (s-t))

private theorem gaussian_mass {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (x : ℝ) :
    let G := fun y : ℝ => (sqrt r)⁻¹ * exp (-b * ((y-x)^2 / r))
    Integrable G ∧ (∫ y, G y) = sqrt (π / b) := by
  intro G
  have he : G = fun y : ℝ => (sqrt r)⁻¹ * exp (-(b/r) * (y-x)^2) := by
    funext y
    unfold G
    congr 2
    ring
  rw [he]
  refine ⟨((integrable_exp_neg_mul_sq (div_pos hb hr)).comp_sub_right x).const_mul _,?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ => exp (-(b/r) * y^2)) x,
    integral_gaussian,show π / (b/r) = r*(π/b) by field_simp, sqrt_mul hr.le,
    inv_mul_cancel_left₀ (sqrt_pos.mpr hr).ne']

private theorem comparison_step {r b C c M V p : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hC : 0 < C) (hc : 0 < c) (hM : 0 < M) (hV : 0 < V)
    (f g u : ℝ → ℝ) (x Z : ℝ)
    (hu : ∀ y, 0 ≤ u y)
    (hl : ∀ y, c / sqrt r * exp (-C*((y-x)^2/r)) ≤ f y)
    (hh : ∀ y, g y ≤ 2*C / sqrt r * exp (-4*b*((y-x)^2/r) + Z))
    (hprev : ∀ y, u y ≤ M * V^(1-p) * exp (b*((y-x)^2/r)))
    (hi : Integrable (fun y => f y * u y)) (hj : Integrable (fun y => g y * u y))
    (hm : (∫ y, f y * u y) = V) :
    (∫ y, g y * u y) ≤ (2*C/c + 2*C*M*sqrt (π/b)) *
      V^(1-p*(C/(C+b))) * exp Z := by
  let D := -log V * p / (C+b)
  let G := fun y : ℝ => (sqrt r)⁻¹ * exp (-b * ((y-x)^2 / r))
  let A := 2*C/c * exp (C*D + Z)
  let E := 2*C*M * V^(1-p) * exp (-b*D + Z)
  obtain ⟨hg,hg'⟩ := gaussian_mass hb hr x
  have dom (y : ℝ) : g y * u y ≤ A * (f y * u y) + E * G y := by
    let W := (y-x)^2/r
    have hw : 0 ≤ W := by unfold W; positivity
    have hf : 0 < f y := lt_of_lt_of_le (by positivity) (hl y)
    have uy := hu y
    rcases le_total W D with h|h
    · refine le_add_of_le_of_nonneg ?_ (by unfold E G; positivity)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ uy
      refine (hh y).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hl y)
        (by unfold A; positivity)))
      change 2*C / sqrt r * exp (-4*b*W + Z) ≤ A * (c / sqrt r * exp (-C*W))
      unfold A
      rw [mul_mul_mul_comm (2*C/c), ← exp_add, show 2*C/c * (c / sqrt r) =
          2*C / sqrt r by field_simp]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)
    refine le_add_of_nonneg_of_le (by unfold A; positivity) ?_
    refine (mul_le_mul (hh y) (hprev y) uy (by positivity)).trans ?_
    change 2*C / sqrt r * exp (-4*b*W + Z) * (M * V^(1-p) * exp (b*W)) ≤
      E * ((sqrt r)⁻¹ * exp (-b*W))
    unfold E
    rw [mul_mul_mul_comm (2*C / sqrt r), ← exp_add, mul_mul_mul_comm (2*C*M * V^(1-p)),
      ← exp_add,show 2*C / sqrt r * (M * V^(1-p)) = 2*C*M * V^(1-p) * (sqrt r)⁻¹ by
        rw [div_eq_mul_inv]; ring]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)
  have he := integral_mono hj ((hi.const_mul A).fun_add (hg.const_mul E)) dom
  rw [integral_add (hi.const_mul A) (hg.const_mul E),integral_const_mul,integral_const_mul,
    hm,hg'] at he
  refine he.trans_eq ?_
  have h₁ : exp (C*D + Z) * V = V^(1-p*(C/(C+b))) * exp Z := by
    rw [rpow_def_of_pos hV,← exp_add,← exp_log hV,log_exp,← exp_add]
    unfold D
    congr 1
    ring
  have h₂ : V^(1-p) * exp (-b*D + Z) = V^(1-p*(C/(C+b))) * exp Z := by
    rw [rpow_def_of_pos hV,rpow_def_of_pos hV,← exp_add,← exp_add]
    unfold D
    congr 1
    field_simp
    ring
  unfold A E
  rw [mul_assoc (2*C/c),h₁,mul_assoc (2*C*M),h₂]
  ring

variable {v : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ → ℝ} {c C B : ℝ}

private theorem shifted_upper {r d : ℝ} (hc : 0 < c) (hC : 0 < C) (hr : 0 < r)
    (hd : r/2 ≤ d) (hd' : d ≤ 2*r) (x y z : ℝ) :
    C / sqrt d * exp (-c * (y-z)^2 / d) ≤
      2*C / sqrt r * exp (-4*(c/16)*((y-x)^2/r) + 8*(c/16)*((z-x)^2/r)) := by
  have h : 0 < d := by linarith
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · have hs : sqrt r ≤ 2 * sqrt d := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt hr.le,sq_sqrt h.le]
      linarith
    rw [div_le_div_iff₀ (sqrt_pos.mpr h) (sqrt_pos.mpr hr)]
    nlinarith
  apply exp_le_exp.mpr
  rw [neg_mul, neg_div]
  refine (neg_le_neg (div_le_div_of_nonneg_left (by positivity) h hd')).trans ?_
  field_simp
  nlinarith only [sq_nonneg (y+ x-2*z)]

private theorem GaussianWindow.next {T : ℝ} (H : GaussianWindow v K c C B T)
    {s r z t M p : ℝ} (hs : s ∈ Icc (3/4 : ℝ) T) (hr : 0 < r) (hr' : r ≤ 1/2)
    (ht : t ∈ Icc (1/4 : ℝ) T) (hd : r/2 ≤ t-(s-r)) (hd' : t-(s-r) ≤ 2*r)
    (x : ℝ) (hm : 0 < M)
    (hp : ∀ y, v (s-r) y ≤ M * (v s x)^(1-p) * exp (c/16*((y-x)^2/r))) :
    v t z ≤ (2*C/c + 2*C*M*sqrt (π/(c/16))) *
      (v s x)^(1-p*(C/(C+c/16))) * exp (8*(c/16)*((z-x)^2/r)) := by
  have hc := H.lower_pos
  have hC := H.upper_pos
  have hs' : s ∈ Icc (1/4 : ℝ) T := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hu : s-r ∈ Icc (1/4 : ℝ) T := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hx : s ∈ Ioc (s-r) T := ⟨by linarith,hs'.2⟩
  have hz : t ∈ Ioc (s-r) T := ⟨by linarith,ht.2⟩
  obtain ⟨hi,he⟩ := H.compose _ hu _ hx x
  obtain ⟨hj,he'⟩ := H.compose _ hu _ hz z
  rw [← he']
  refine comparison_step hr (by positivity) hC hc hm (H.values _ hs' x).1
    _ _ _ x _ (fun y => (H.values _ hu y).1.le) ?_ ?_ hp hi hj he
  · intro y
    simpa only [sub_sub_cancel, mul_div_assoc] using (H.bounds _ hu _ hx x y).1
  intro y
  exact (H.bounds _ hu _ hz z y).2.trans (shifted_upper hc hC hr hd hd' x y z)

private def radius (n : ℕ) : ℝ := (1/2) * (1/8:ℝ)^n

private theorem radius_bounds (n : ℕ) : radius n ∈ Ioc (0:ℝ) (1/2) := by
  unfold radius
  exact ⟨by positivity, mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))⟩

private theorem envelopes (T : ℝ) (hc : 0 < c) (hC : 0 < C) (hB : 0 < B) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ v K, GaussianWindow v K c C B T →
    ∀ s ∈ Icc (3/4 : ℝ) T, ∀ x y, v (s-radius n) y ≤
      M * (v s x)^(1-(C/(C+c/16))^n) * exp (c/16*((y-x)^2/radius n)) := by
  induction n with
  | zero =>
    refine ⟨B,hB,fun v K H s hs x y => ?_⟩
    have hu : s-radius 0 ∈ Icc (1/4 : ℝ) T := by
      simp only [radius,pow_zero,mul_one,mem_Icc]
      constructor <;> linarith [hs.1,hs.2]
    rw [pow_zero,sub_self,rpow_zero,mul_one]
    exact (H.values _ hu y).2.trans (le_mul_of_one_le_right hB.le
      (one_le_exp_iff.mpr (by unfold radius; positivity)))
  | succ n ih =>
    obtain ⟨M,hm,h⟩ := ih
    refine ⟨2*C/c + 2*C*M*sqrt (π/(c/16)),by positivity,fun v K H s hs x y => ?_⟩
    obtain ⟨hr,hr'⟩ := radius_bounds n
    have he : radius (n+1) = radius n / 8 := by unfold radius; rw [pow_succ]; ring
    have hu : s-radius (n+1) ∈ Icc (1/4 : ℝ) T :=
      ⟨by linarith [hs.1],by linarith [hs.2]⟩
    rw [pow_succ,show c/16 * ((y-x)^2 / radius (n+1)) =
      8*(c/16)*((y-x)^2/radius n) by rw [he]; ring]
    exact H.next hs hr hr' hu (by linarith) (by linarith) x hm (h v K H s hs x)

/-- Lemma 1, with constants uniform over every flow satisfying the same
two Gaussian estimates and the same strip bound. -/
theorem window_comparison (T : ℝ) (hc : 0 < c) (hC : 0 < C) (hB : 0 < B)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧ ∀ v K, GaussianWindow v K c C B T →
      ∀ s ∈ Icc (3/4 : ℝ) T, ∀ t ∈ Icc (3/4 : ℝ) T, ∀ x z : ℝ,
      |s-t| ≤ ε^2 → |x-z| ≤ ε → v t z ≤ L * (v s x)^θ := by
  let q := C / (C+c/16)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := (div_lt_one (by positivity : 0 < C+c/16)).mpr (by linarith)
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').eventually
    (gt_mem_nhds (sub_pos.mpr hθ')) |>.exists
  obtain ⟨M,hm,h⟩ := envelopes T hc hC hB n
  let r := radius n
  obtain ⟨hr,hr'⟩ := radius_bounds n
  have hr₀ : 0 < r := hr
  let L := 2*C/c + 2*C*M*sqrt (π/(c/16))
  have hl : 0 < L := by unfold L; positivity
  refine ⟨sqrt (r/2),max B (L*exp (c/4)),by positivity,lt_max_of_lt_left hB,
    fun v K H s hs t ht x z htime hspace => ?_⟩
  rw [sq_sqrt (by positivity)] at htime
  have ht' : t ∈ Icc (1/4 : ℝ) T := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hv := (H.values s ⟨by linarith [hs.1],by linarith [hs.2]⟩ x).1
  rcases le_total 1 (v s x) with hv'|hv'
  · exact (H.values _ ht' z).2.trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (le_trans hB.le (le_max_left _ _)) (one_le_rpow hv' hθ.le)))
  obtain ⟨h₁,h₂⟩ := abs_le.mp htime
  have hz := H.next (z := z) hs hr₀ hr' ht' (by linarith) (by linarith) x hm (h v K H s hs x)
  have he : (z-x)^2 / r ≤ 1/2 := by
    rw [div_le_iff₀ hr₀,← neg_sq (z-x),neg_sub,← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _) |>.mpr hspace).trans_eq
      ((sq_sqrt (by positivity)).trans (by ring))
  have he' : 8*(c/16)*((z-x)^2 / r) ≤ c/4 := by nlinarith
  have hp : θ ≤ 1-q^n*q := by
    have := mul_le_of_le_one_right (pow_nonneg hq.le n) hq'.le
    linarith
  refine hz.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul
    ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr he') hl.le).trans (le_max_right _ _))
    (rpow_le_rpow_of_exponent_ge hv hv' hp) (by positivity) (le_trans hB.le (le_max_left _ _))

/-- Lemma 1, with constants uniform over every flow satisfying the same
two Gaussian estimates and the same strip bound. -/
theorem multiscale_comparison (hc : 0 < c) (hC : 0 < C) (hB : 0 < B)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧ ∀ v K, GaussianFlow v K c C B →
      ∀ s ∈ Icc (3/4 : ℝ) (9/4), ∀ t ∈ Icc (3/4 : ℝ) (9/4), ∀ x z : ℝ,
      |s-t| ≤ ε^2 → |x-z| ≤ ε → v t z ≤ L * (v s x)^θ := by
  obtain ⟨ε,L,hε,hL,h⟩ := window_comparison 3 hc hC hB hθ hθ'
  refine ⟨ε,L,hε,hL,fun v K H s hs t ht => ?_⟩
  exact h v K ⟨hc,hC,hB,H.values,H.compose,H.bounds⟩ s ⟨hs.1,by linarith [hs.2]⟩
    t ⟨ht.1,by linarith [ht.2]⟩

end
end LSV.Calibration.V5
