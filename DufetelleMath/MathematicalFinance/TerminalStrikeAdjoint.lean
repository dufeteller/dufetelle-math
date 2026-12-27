/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.SemiStaticHedge
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! Distributional terminal strike risk and the digital jump
contribution. -/

open Real Set MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Pair a bounded terminal against the distributional
spot generator transferred onto a smooth signed test profile. -/
noncomputable def terminalStrikeAdjoint (f q : ℝ → ℝ) : ℝ :=
  ∫ z, f z*(deriv (deriv q) z+deriv q z)

/-- The terminal adjoint agrees with the classical weak pairing
against the spot generator on smooth test payoffs. -/
theorem terminalStrikeAdjoint_eq_smooth_generator (f q : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 (deriv f))
    (hq : ContDiff ℝ 1 q) (hq' : ContDiff ℝ 1 (deriv q)) (hs : HasCompactSupport q) :
    terminalStrikeAdjoint f q = ∫ z, (deriv (deriv f) z-deriv f z)*q z := by
  let L := fun x => f x*deriv q x-deriv f x*q x+f x*q x
  let g := fun x => f x*(deriv (deriv q) x+deriv q x)
  let d := fun x => (deriv (deriv f) x-deriv f x)*q x
  have hL : ContDiff ℝ 1 L := ((hf.mul hq').sub (hf'.mul hq)).add (hf.mul hq)
  have hLS : HasCompactSupport L := (hs.deriv.mul_left.sub hs.mul_left).add hs.mul_left
  have hLI : Integrable (deriv L) volume :=
    hL.continuous_deriv_one.integrable_of_hasCompactSupport hLS.deriv
  have hZero : (∫ x, deriv L x) = 0 := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hLI.integrableOn hLI.integrableOn,
      hLS.integral_Iic_deriv_eq hL,hLS.integral_Ioi_deriv_eq hL,add_neg_cancel]
  have hEq : deriv L = fun x => g x-d x := by
    funext x
    have H := ((((hf.differentiable one_ne_zero x).hasDerivAt.mul
        (hq'.differentiable one_ne_zero x).hasDerivAt).sub
        ((hf'.differentiable one_ne_zero x).hasDerivAt.mul
          (hq.differentiable one_ne_zero x).hasDerivAt)).add
        ((hf.differentiable one_ne_zero x).hasDerivAt.mul
          (hq.differentiable one_ne_zero x).hasDerivAt)).deriv
    change deriv L x = _ at H
    rw [H]
    dsimp only [g,d]
    ring
  have hg : Integrable g volume :=
    (hf.continuous.mul (hq'.continuous_deriv_one.add hq'.continuous)).integrable_of_hasCompactSupport
      (hs.deriv.deriv.add hs.deriv).mul_left
  have hd : Integrable d volume :=
    ((hf'.continuous_deriv_one.sub hf'.continuous).mul hq.continuous).integrable_of_hasCompactSupport
      hs.mul_left
  rw [hEq,integral_sub hg hd] at hZero
  exact sub_eq_zero.mp hZero

/-- The shock of a digital at k picks out the negative derivative
and negative value of the weighted profile at the strike. -/
theorem terminalStrikeAdjoint_digital (q : ℝ → ℝ) (k : ℝ)
    (hC : ContDiff ℝ 1 q) (hC' : ContDiff ℝ 1 (deriv q)) (hs : HasCompactSupport q) :
    terminalStrikeAdjoint ((Ioi k).indicator (fun _ : ℝ => (1:ℝ))) q =
      -(deriv q k+q k) := by
  have hD : Integrable (deriv q) volume := hC'.continuous.integrable_of_hasCompactSupport hs.deriv
  have hD₂ : Integrable (deriv (deriv q)) volume :=
    (hC'.continuous_deriv_one).integrable_of_hasCompactSupport hs.deriv.deriv
  unfold terminalStrikeAdjoint
  have he : (fun z => (Ioi k).indicator (fun _ : ℝ => (1:ℝ)) z*
      (deriv (deriv q) z+deriv q z)) =
      (Ioi k).indicator (fun z => deriv (deriv q) z+deriv q z) := by
    funext z
    by_cases hz : z ∈ Ioi k <;> simp [hz]
  rw [he,integral_indicator measurableSet_Ioi,integral_add hD₂.integrableOn hD.integrableOn,
    hs.deriv.integral_Ioi_deriv_eq hC',hs.integral_Ioi_deriv_eq hC]
  ring

/-- In log-price, a vanilla put selects the value of the adjoint
test profile at the log strike, scaled by the strike. -/
theorem terminalStrikeAdjoint_put (q : ℝ → ℝ) {K : ℝ} (hK : 0 < K)
    (hC : ContDiff ℝ 1 q) (hC' : ContDiff ℝ 1 (deriv q)) (hs : HasCompactSupport q) :
    terminalStrikeAdjoint (fun x => putPayoff K (Real.exp x)) q = K*q (Real.log K) := by
  let k := Real.log K
  let L := fun x => (K-Real.exp x)*deriv q x+K*q x
  have hExp : Real.exp k = K := Real.exp_log hK
  have hL (x : ℝ) : HasDerivAt L ((K-Real.exp x)*(deriv (deriv q) x+deriv q x)) x := by
    have h := (((Real.hasDerivAt_exp x).const_sub K).mul
      ((hC'.differentiable one_ne_zero) x).hasDerivAt).add
        (((hC.differentiable one_ne_zero) x).hasDerivAt.const_mul K)
    convert h using 1
    ring
  have hLC : ContDiff ℝ 1 L :=
    ((contDiff_const.sub Real.contDiff_exp).mul hC').add (contDiff_const.mul hC)
  have hLS : HasCompactSupport L := (hs.deriv.mul_left).add (hs.mul_left)
  let W := fun x => (K-Real.exp x)*(deriv (deriv q) x+deriv q x)
  have he : (fun z => putPayoff K (Real.exp z)*(deriv (deriv q) z+deriv q z)) =
      (Iic k).indicator W := by
    funext z
    by_cases hz : z ∈ Iic k
    · have hE := Real.exp_le_exp.mpr (show z ≤ k from hz)
      rw [hExp] at hE
      simp [indicator_of_mem hz, W, putPayoff,max_eq_left (sub_nonneg.mpr hE)]
    · have hE := Real.exp_le_exp.mpr (le_of_lt (lt_of_not_ge (show ¬ z ≤ k from hz)))
      rw [hExp] at hE
      simp [indicator_of_notMem hz, putPayoff,max_eq_right (sub_nonpos.mpr hE)]
  unfold terminalStrikeAdjoint
  rw [he,integral_indicator measurableSet_Iic]
  have hd : W = deriv L := funext fun z => (hL z).deriv.symm
  rw [hd,hLS.integral_Iic_deriv_eq hLC]
  simp [L,k,Real.exp_log hK]

/-- Substitute the strike-price shock into the terminal adjoint
using the exact ratio of marked to unmarked variance-weighted
densities. -/
theorem terminalStrikeAdjoint_eq_of_putCurve_shock (f h A M p : ℝ → ℝ)
    (hA : ∀ x, 0 < A x) (hp : ∀ x, p x = Real.exp x*h x*A x) :
    terminalStrikeAdjoint f (fun x => h x*M x) =
      terminalStrikeAdjoint f (fun x => Real.exp (-x)*(M x/A x)*p x) := by
  congr 1
  funext x
  rw [hp,Real.exp_neg]
  field_simp [(Real.exp_pos x).ne',(hA x).ne']

/-- A smooth wing direction can vanish at every quoted strike and
at the ATM coordinate while having derivative one at the digital
strike, including when that strike is already quoted. -/
theorem exists_terminal_digital_direction (K : Finset ℝ) {x₀ k : ℝ} (hk : k ≠ x₀) :
    ∃ h : ℝ → ℝ, HasCompactSupport h ∧ ContDiff ℝ (⊤ : ℕ∞) h ∧
      (∀ x ∈ K, h x = 0) ∧ h x₀ = 0 ∧ h k = 0 ∧ HasDerivAt h 1 k := by
  classical
  let S : Set ℝ := ((K.erase k : Finset ℝ) : Set ℝ) ∪ {x₀}
  have hS : S.Finite := (K.erase k).finite_toSet.union (finite_singleton x₀)
  have hAvoid : k ∈ Sᶜ := by
    intro h
    rcases h with h | h
    · exact Finset.notMem_erase k K h
    · exact hk h
  obtain ⟨b,hbS,hbComp,hbC,_,hb⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hS.isClosed.isOpen_compl.mem_nhds hAvoid)
  let h := fun x => (x-k)*b x
  have hbZero (x : ℝ) (hx : x ∈ S) : b x = 0 :=
    not_not.mp fun hn => (hbS (subset_closure hn)) hx
  refine ⟨h,hbComp.mul_left,((contDiff_id.sub contDiff_const).mul hbC),?_,?_,by simp [h],?_⟩
  · intro x hx
    by_cases he : x=k
    · simp [h,he]
    · simp [h,hbZero x (Or.inl (Finset.mem_erase.mpr ⟨he,hx⟩))]
  · simp [h,hbZero x₀ (Or.inr rfl)]
  · have hB := ((hbC.differentiable (by simp)) k).hasDerivAt
    have hD := ((hasDerivAt_id k).sub_const k).mul hB
    convert hD using 1
    · rfl
    · simp [hb]

/-- At a vanishing quoted-price direction, a digital payoff has
nonzero first response whenever its marked density is positive
and the direction has nonzero slope. -/
theorem terminalStrikeAdjoint_digital_ne_zero_of_strike_slope
    {h M : ℝ → ℝ} {k d : ℝ} (hz : h k = 0) (hd : HasDerivAt h d k) (hd₀ : d ≠ 0)
    (hM : 0 < M k) (hMD : DifferentiableAt ℝ M k) (hs : HasCompactSupport (fun x => h x*M x))
    (hC : ContDiff ℝ 1 (fun x => h x*M x))
    (hC' : ContDiff ℝ 1 (deriv (fun x => h x*M x))) :
    terminalStrikeAdjoint ((Ioi k).indicator (fun _ : ℝ => (1:ℝ))) (fun x => h x*M x) =
      -d*M k ∧ -d*M k ≠ 0 := by
  rw [terminalStrikeAdjoint_digital _ _ hC hC' hs]
  have h : HasDerivAt (fun x => h x*M x) (d*M k+h k*deriv M k) k := hd.mul hMD.hasDerivAt
  rw [h.deriv,hz,zero_mul,add_zero,zero_mul,add_zero,neg_mul]
  exact ⟨rfl,neg_ne_zero.mpr (mul_ne_zero hd₀ hM.ne')⟩

private theorem terminalStrikeAdjoint_pairings_of_profile (K : Finset ℝ) (k : ℝ)
    (M A : ℝ → ℝ) (hM : ContDiff ℝ 2 M) (hA : ContDiff ℝ 2 A) (hMk : 0 < M k)
    {h : ℝ → ℝ} (hh : HasCompactSupport h) (hC : ContDiff ℝ (⊤ : ℕ∞) h)
    (hK : ∀ j ∈ K, h j = 0) (hk₀ : h k = 0) (hk' : HasDerivAt h 1 k) :
    (∀ j ∈ K, terminalStrikeAdjoint
      (fun x => putPayoff (Real.exp j) (Real.exp x)) (fun x => h x*A x) = 0) ∧
    terminalStrikeAdjoint ((Ioi k).indicator (fun _ : ℝ => (1:ℝ))) (fun x => h x*M x) = -M k := by
  have hc : ContDiff ℝ (2:WithTop ℕ∞) h := hC.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hOrder : (1:WithTop ℕ∞) ≤ 2 := by norm_num
  have hOne {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (deriv g) := by
    apply ContDiff.deriv'
    simpa only [one_add_one_eq_two] using hg
  have hCM := hc.mul hM
  have hCA := hc.mul hA
  constructor
  · intro j hj
    rw [terminalStrikeAdjoint_put _ (Real.exp_pos j) (hCA.of_le hOrder) (hOne hCA)
      hh.mul_right,Real.log_exp,hK j hj,zero_mul,mul_zero]
  · have hMd : DifferentiableAt ℝ M k := hM.differentiable (by norm_num) k
    have h := (terminalStrikeAdjoint_digital_ne_zero_of_strike_slope hk₀ hk' one_ne_zero hMk
      hMd hh.mul_right (hCM.of_le hOrder) (hOne hCM)).1
    simpa only [neg_mul,one_mul] using h

/-- The terminal-window adjoint separates a digital from all the
specified puts, even if its own strike is among the quotes. -/
theorem exists_terminal_direction_separates_digital_from_puts
    (K : Finset ℝ) {x₀ k : ℝ} (hk : k ≠ x₀) (M A : ℝ → ℝ)
    (hM : ContDiff ℝ 2 M) (hA : ContDiff ℝ 2 A) (hMk : 0 < M k) :
    ∃ h : ℝ → ℝ, HasCompactSupport h ∧ h x₀ = 0 ∧
      (∀ j ∈ K, terminalStrikeAdjoint
        (fun x => putPayoff (Real.exp j) (Real.exp x)) (fun x => h x*A x) = 0) ∧
      terminalStrikeAdjoint ((Ioi k).indicator (fun _ : ℝ => (1:ℝ))) (fun x => h x*M x) = -M k := by
  obtain ⟨h,hh,hC,hK,h₀,hk₀,hk'⟩ := exists_terminal_digital_direction K hk
  exact ⟨h,hh,h₀,terminalStrikeAdjoint_pairings_of_profile K k M A hM hA hMk hh hC hK hk₀ hk'⟩

/-- A physical variance direction separates the digital even if its
threshold is at the ATM coordinate. -/
theorem exists_terminal_direction_separates_digital_from_puts_at_any_strike
    (K : Finset ℝ) (x₀ k : ℝ) (M A : ℝ → ℝ)
    (hM : ContDiff ℝ 2 M) (hA : ContDiff ℝ 2 A) (hMk : 0 < M k) :
    ∃ h : ℝ → ℝ, HasCompactSupport h ∧ h x₀ = 0 ∧
      (∀ j ∈ K, terminalStrikeAdjoint
        (fun x => putPayoff (Real.exp j) (Real.exp x)) (fun x => h x*A x) = 0) ∧
      terminalStrikeAdjoint ((Ioi k).indicator (fun _ : ℝ => (1:ℝ))) (fun x => h x*M x) = -M k := by
  classical
  obtain ⟨h,hh,hC,hK,_,hk₀,hk'⟩ := exists_terminal_digital_direction
    (insert x₀ K) (x₀ := k+1) (k := k) (by linarith)
  refine ⟨h,hh,hK _ (Finset.mem_insert_self _ _),?_⟩
  exact terminalStrikeAdjoint_pairings_of_profile K k M A hM hA hMk hh hC
    (fun j hj => hK j (Finset.mem_insert_of_mem hj)) hk₀ hk'

/-- Rescaling a terminal window to the unit time interval
preserves the weighted average, with the exact factor δ⁻¹. -/
theorem terminalStrike_window_rescale (χ f : ℝ → ℝ) {T δ : ℝ} (hδ : 0 < δ) :
    (∫ t in (T-δ)..T, χ ((t-(T-δ))/δ)*f t)/δ =
      ∫ u in (0:ℝ)..1, χ u*f (T-δ+δ*u) := by
  let g := fun t => χ ((t-(T-δ))/δ)*f t
  have h := intervalIntegral.integral_comp_add_mul (f := g) (a := 0) (b := 1) hδ.ne' (T-δ)
  simp only [mul_zero,add_zero,mul_one,sub_add_cancel,smul_eq_mul] at h
  have he (u : ℝ) : g (T-δ+δ*u) = χ u*f (T-δ+δ*u) := by
    dsimp only [g]
    rw [add_sub_cancel_left,show δ*u/δ = u by field_simp [hδ.ne']]
  simp_rw [he] at h
  rw [h]
  ring

/-- A modulus of continuity of the terminal response gives an
explicit error for its window average after rescaling. -/
theorem abs_terminalStrike_window_error_le
    (χ f : ℝ → ℝ) {T δ ε : ℝ} (hδ : 0 < δ)
    (hχ : ContinuousOn χ (Icc 0 1)) (hF : ContinuousOn f (Icc (T-δ) T))
    (hE : ∀ t ∈ Icc (T-δ) T, |f t-f T| ≤ ε) :
    |(∫ t in (T-δ)..T, χ ((t-(T-δ))/δ)*f t)/δ-(∫ u in (0:ℝ)..1, χ u)*f T| ≤
      (∫ u in (0:ℝ)..1, |χ u|)*ε := by
  have hAff (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : T-δ+δ*u ∈ Icc (T-δ) T := by
    exact ⟨le_add_of_nonneg_right (mul_nonneg hδ.le hu.1),
      by linarith only [mul_le_mul_of_nonneg_left hu.2 hδ.le]⟩
  have hC : ContinuousOn (fun u => f (T-δ+δ*u)) (Icc (0:ℝ) 1) :=
    hF.comp (by fun_prop) hAff
  have hI₀ : IntervalIntegrable χ volume 0 1 := hχ.intervalIntegrable_of_Icc zero_le_one
  have hI : IntervalIntegrable (fun u => χ u*f (T-δ+δ*u)) volume 0 1 :=
    (hχ.mul hC).intervalIntegrable_of_Icc zero_le_one
  rw [terminalStrike_window_rescale χ f hδ,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub hI (hI₀.mul_const _)]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∫ u in (0:ℝ)..1, ‖χ u*(f (T-δ+δ*u)-f T)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ u in (0:ℝ)..1, |χ u| * ε := by
      apply intervalIntegral.integral_mono_on zero_le_one
      · exact ((hχ.mul (hC.sub continuousOn_const)).intervalIntegrable_of_Icc zero_le_one).norm
      · exact hI₀.abs.mul_const _
      · intro t ht
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul_of_nonneg_left (hE _ (hAff t ht)) (abs_nonneg _)
    _ = _ := intervalIntegral.integral_mul_const _ _

end DufetelleMath.MathematicalFinance
