/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! A posteriori error bounds for the marked calibrated tree. -/

open Finset
open scoped BigOperators

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A normalized variance multiplier has a fibrewise L¹ defect bound
weighted by the exact mass, even when the trial fibre mass is small. -/
theorem sum_calibratedTree_fibre_ratio_defect_le
    {ι : Type*} [Fintype ι] (p pTrial v : ι → ℝ)
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hp : ∀ i, 0 ≤ p i) (hpTrial : ∀ i, 0 ≤ pTrial i)
    (hP : 0 < ∑ i,p i) (hPTrial : 0 < ∑ i,pTrial i) (hv : ∀ i, v i ∈ Set.Icc lo hi) :
    let M := (∑ i,p i*v i)/(∑ i,p i)
    let MTrial := (∑ i,pTrial i*v i)/(∑ i,pTrial i)
    (∑ i,p i*|v i/M-v i/MTrial|) ≤ ((hi-lo)/lo)*(∑ i,|p i-pTrial i|) := by
  intro M MTrial
  let A := ∑ i,p i*v i
  let ATrial := ∑ i,pTrial i*v i
  let q := ∑ i,p i
  let qTrial := ∑ i,pTrial i
  change 0 < q at hP
  change 0 < qTrial at hPTrial
  have hMean (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hf₀ : 0 < ∑ i,f i) :
      (∑ i,f i*v i)/(∑ i,f i) ∈ Set.Icc lo hi := by
    constructor
    · apply (le_div_iff₀ hf₀).mpr
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => by
        rw [mul_comm lo]
        exact mul_le_mul_of_nonneg_left (hv i).1 (hf i))
    · apply (div_le_iff₀ hf₀).mpr
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => by
        rw [mul_comm hi]
        exact mul_le_mul_of_nonneg_left (hv i).2 (hf i))
  have hM : M ∈ Set.Icc lo hi := hMean p hp hP
  have hMTrial : MTrial ∈ Set.Icc lo hi := hMean pTrial hpTrial hPTrial
  have hMpos : 0 < M := hlo.trans_le hM.1
  have hMTrialpos : 0 < MTrial := hlo.trans_le hMTrial.1
  have hA : A = q*M := by exact (mul_div_cancel₀ A hP.ne').symm
  have hATrial : ATrial = qTrial*MTrial := by exact (mul_div_cancel₀ ATrial hPTrial.ne').symm
  have hDiff : A-q*MTrial = ∑ i,(v i-MTrial)*(p i-pTrial i) := by
    calc
      _ = A-q*MTrial-(ATrial-qTrial*MTrial) := by rw [hATrial,sub_self,sub_zero]
      _ = _ := by
        have expand (f : ι → ℝ) :
            (∑ i, (v i-MTrial)*f i) = (∑ i, f i*v i)-(∑ i, f i)*MTrial := by
          simp only [sub_mul,Finset.sum_sub_distrib]
          simp_rw [mul_comm _ (f _)]
          rw [Finset.sum_mul]
        simp only [mul_sub,Finset.sum_sub_distrib,expand]
        rfl
  have hAbs : |A-q*MTrial| ≤ (hi-lo)*(∑ i,|p i-pTrial i|) := by
    rw [hDiff,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    have h : |v i-MTrial| ≤ hi-lo := abs_le.mpr
      ⟨by linarith only [(hv i).1,hMTrial.2],by linarith only [(hv i).2,hMTrial.1]⟩
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have he (i : ι) :
      p i*|v i/M-v i/MTrial| = (p i*v i)*(|M-MTrial|/(M*MTrial)) := by
    rw [show v i/M-v i/MTrial = v i*(MTrial-M)/(M*MTrial) by field_simp [hMpos.ne',hMTrialpos.ne'],
      abs_div,abs_mul,abs_of_nonneg (hlo.le.trans (hv i).1),abs_of_pos (mul_pos hMpos hMTrialpos),abs_sub_comm MTrial M]
    ring
  have hEq : (∑ i,p i*|v i/M-v i/MTrial|) = |A-q*MTrial|/MTrial := by
    simp_rw [he]
    rw [← Finset.sum_mul,show (∑ i,p i*v i) = A from rfl,hA,
      show q*M-q*MTrial = q*(M-MTrial) by ring,abs_mul,abs_of_pos hP]
    field_simp [hMpos.ne',hMTrialpos.ne']
  rw [hEq]
  exact (div_le_div₀ (mul_nonneg (sub_nonneg.mpr hhi) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
    hAbs hlo hMTrial.1).trans_eq (by ring)

/-- Applying a stochastic kernel to a signed finite row is contractive
in the sum of absolute masses. -/
private theorem sum_abs_finite_kernel_apply_le
    {ι κ : Type*} [Fintype ι] [Fintype κ] (K : ι → κ → ℝ) (z : ι → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hKOne : ∀ i, ∑ j,K i j = 1) :
    (∑ j,|∑ i,z i*K i j|) ≤ ∑ i,|z i| := by
  calc
    _ ≤ ∑ j,∑ i,|z i*K i j| := Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [abs_mul,abs_of_nonneg (hK _ _),← Finset.mul_sum,hKOne,mul_one]

/-- A moving and a holding law differ by at most two in ℓ¹. -/
private theorem sum_abs_stochastic_row_sub_le
    {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hpOne : ∑ i,p i = 1) (hqOne : ∑ i,q i = 1) :
    (∑ i,|p i-q i|) ≤ 2 := by
  calc
    _ ≤ ∑ i, (p i+q i) := Finset.sum_le_sum (fun i _ =>
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp i),abs_of_nonneg (hq i)]))
    _ = _ := by rw [Finset.sum_add_distrib,hpOne,hqOne]; norm_num

/-- Error of one finite marked recalibration step with an arbitrary
admissible trial row. The defect includes all marking at this step. -/
theorem sum_calibratedTree_marked_defect_step_le
    {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
    (p trial v : ι × κ → ℝ) (a : ι → ℝ)
    (move hold : (ι × κ) → σ → ℝ) (mark : σ → ℝ)
    (z zTrial : ι × κ → ℝ) (nextTrial : σ → ℝ)
    {lo hi amax E residual : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (hA : 0 ≤ amax)
    (hp : ∀ i, 0 ≤ p i) (hTrial : ∀ i, 0 ≤ trial i)
    (hP : ∀ x, 0 < ∑ y,p (x,y)) (hPTrial : ∀ x, 0 < ∑ y,trial (x,y))
    (hv : ∀ i, v i ∈ Set.Icc lo hi) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ amax)
    (hMove : ∀ i j, 0 ≤ move i j) (hHold : ∀ i j, 0 ≤ hold i j)
    (hMoveOne : ∀ i, ∑ j,move i j = 1) (hHoldOne : ∀ i, ∑ j,hold i j = 1)
    (hmark : ∀ j, |mark j| ≤ 1) (hz : ∀ i, |z i| ≤ p i)
    (hEp : (∑ i,|p i-trial i|) ≤ E) (hEz : (∑ i,|z i-zTrial i|) ≤ E) :
    let M := fun x => (∑ y,p (x,y)*v (x,y))/(∑ y,p (x,y))
    let MTrial := fun x => (∑ y,trial (x,y)*v (x,y))/(∑ y,trial (x,y))
    let J := fun i : ι × κ => a i.1*(v i/M i.1)
    let JTrial := fun i : ι × κ => a i.1*(v i/MTrial i.1)
    (∀ i, 0 ≤ JTrial i ∧ JTrial i ≤ 1) →
    let K := fun i j => J i*move i j+(1-J i)*hold i j
    let KTrial := fun i j => JTrial i*move i j+(1-JTrial i)*hold i j
    let exactStep := fun j => mark j*(∑ i,z i*K i j)
    let trialStep := fun j => mark j*(∑ i,zTrial i*KTrial i j)
    (∑ j,|trialStep j-nextTrial j|) ≤ residual →
    (∑ j,|exactStep j-nextTrial j|) ≤ (1+2*amax*((hi-lo)/lo))*E+residual := by
  intro M MTrial J JTrial hJTrial K KTrial exactStep trialStep hr
  have hKTrial (i : ι × κ) (j : σ) : 0 ≤ KTrial i j := by
    exact add_nonneg (mul_nonneg (hJTrial i).1 (hMove i j))
      (mul_nonneg (sub_nonneg.mpr (hJTrial i).2) (hHold i j))
  have hKTrialOne (i : ι × κ) : ∑ j,KTrial i j = 1 := by
    simp only [KTrial,Finset.sum_add_distrib,← Finset.mul_sum,hMoveOne,hHoldOne,mul_one]
    ring
  let E₁ := fun j => ∑ i,(z i-zTrial i)*KTrial i j
  let E₂ := fun j => ∑ i,z i*(K i j-KTrial i j)
  have hE₁ : ∑ j,|E₁ j| ≤ E := (sum_abs_finite_kernel_apply_le KTrial _ hKTrial hKTrialOne).trans hEz
  have hK (i : ι × κ) (j : σ) : K i j-KTrial i j = (J i-JTrial i)*(move i j-hold i j) := by
    dsimp only [K,KTrial]
    ring
  have hK₂ (i : ι × κ) : ∑ j,|K i j-KTrial i j| ≤ 2*|J i-JTrial i| := by
    simp_rw [hK,abs_mul,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_abs_stochastic_row_sub_le (move i) (hold i)
      (hMove i) (hHold i) (hMoveOne i) (hHoldOne i)) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hJ (i : ι × κ) : |J i-JTrial i| ≤ amax*|v i/M i.1-v i/MTrial i.1| := by
    dsimp only [J,JTrial]
    rw [← mul_sub,abs_mul,abs_of_nonneg (ha i.1).1]
    exact mul_le_mul_of_nonneg_right (ha i.1).2 (abs_nonneg _)
  have hC (i : ι × κ) : |z i| *(∑ j,|K i j-KTrial i j|) ≤
      (2*amax)*(p i*|v i/M i.1-v i/MTrial i.1|) := by
    have h₂ := (hK₂ i).trans (mul_le_mul_of_nonneg_left (hJ i) (by norm_num))
    exact (mul_le_mul (hz i) h₂ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (hp i)).trans_eq (by ring)
  have hRatio : (∑ i,p i*|v i/M i.1-v i/MTrial i.1|) ≤ ((hi-lo)/lo)*E := by
    have hF (x : ι) := sum_calibratedTree_fibre_ratio_defect_le (fun y => p (x,y))
      (fun y => trial (x,y)) (fun y => v (x,y)) hlo hhi
      (fun y => hp (x,y)) (fun y => hTrial (x,y)) (hP x) (hPTrial x) (fun y => hv (x,y))
    calc
      _ = ∑ x,∑ y,p (x,y)*|v (x,y)/M x-v (x,y)/MTrial x| := Fintype.sum_prod_type _
      _ ≤ ∑ x, ((hi-lo)/lo)*(∑ y,|p (x,y)-trial (x,y)|) := Finset.sum_le_sum (fun x _ => hF x)
      _ = ((hi-lo)/lo)*(∑ i,|p i-trial i|) := by
        rw [← Finset.mul_sum,Fintype.sum_prod_type]
      _ ≤ _ := mul_le_mul_of_nonneg_left hEp (div_nonneg (sub_nonneg.mpr hhi) hlo.le)
  have hE₂ : (∑ j,|E₂ j|) ≤ 2*amax*((hi-lo)/lo)*E := by
    calc
      _ ≤ ∑ j,∑ i,|z i*(K i j-KTrial i j)| := Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ i,|z i| *(∑ j,|K i j-KTrial i j|) := by
        rw [Finset.sum_comm]
        simp only [abs_mul,← Finset.mul_sum]
      _ ≤ ∑ i,(2*amax)*(p i*|v i/M i.1-v i/MTrial i.1|) := Finset.sum_le_sum (fun i _ => hC i)
      _ ≤ _ := by
        rw [← Finset.mul_sum,show 2*amax*((hi-lo)/lo)*E = (2*amax)*(((hi-lo)/lo)*E) by ring]
        exact mul_le_mul_of_nonneg_left hRatio (mul_nonneg (by norm_num) hA)
  have hStep (j : σ) : |exactStep j-trialStep j| ≤ |E₁ j|+|E₂ j| := by
    have he : exactStep j-trialStep j = mark j*(E₁ j+E₂ j) := by
      simp only [exactStep,trialStep,E₁,E₂,sub_mul,mul_sub,Finset.sum_sub_distrib]
      ring
    rw [he,abs_mul]
    exact ((mul_le_mul_of_nonneg_right (hmark j) (abs_nonneg _)).trans_eq (one_mul _)).trans (abs_add_le _ _)
  calc
    _ ≤ ∑ j,(|exactStep j-trialStep j|+|trialStep j-nextTrial j|) := Finset.sum_le_sum (fun j _ => by
      rw [show exactStep j-nextTrial j = (exactStep j-trialStep j)+(trialStep j-nextTrial j) by ring]
      exact abs_add_le _ _)
    _ ≤ (E+2*amax*((hi-lo)/lo)*E)+residual := by
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ hr
      exact (Finset.sum_le_sum (fun j _ => hStep j)).trans (by
        rw [Finset.sum_add_distrib]
        exact add_le_add hE₁ hE₂)
    _ = _ := by ring

/-- Propagate residual budgets for an admissible trial trajectory. -/
def calibratedTreeDefectBudget {𝕜 : Type*} [Ring 𝕜]
    (d initial : 𝕜) (a residual : ℕ → 𝕜) : ℕ → 𝕜
  | 0 => initial
  | n+1 => (1+2*a n*d)*calibratedTreeDefectBudget d initial a residual n+residual n

/-- Summable supremum bounds on terminal awards transfer the maximum
row error to the price error. -/
theorem abs_calibratedTree_terminal_price_defect_le
    {ι σ : Type*} [Fintype ι] [Fintype σ]
    (z trial award : ι → σ → ℝ) (c : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i, 0 ≤ c i) (hAward : ∀ i j, |award i j| ≤ c i)
    (hNorm : (∑ i,c i) ≤ 1) (hError : ∀ i, (∑ j,|z i j-trial i j|) ≤ B) :
    |(∑ i,∑ j,award i j*z i j)-(∑ i,∑ j,award i j*trial i j)| ≤ B := by
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  calc
    _ ≤ ∑ i,|∑ j,award i j*(z i j-trial i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,c i*B := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ j,c i*|z i j-trial i j| := Finset.sum_le_sum (fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hAward i j) (abs_nonneg _))
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hError i) (hc i)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hNorm hB).trans_eq (one_mul _)

/-- The a posteriori tree error recurrence gives a price certificate at
any finite horizon, with the actual residual of each marked step. -/
theorem abs_calibratedTree_price_le_defect_budget
    {ι σ : Type*} [Fintype ι] [Fintype σ]
    (z trial award : ι → σ → ℝ) (c : ι → ℝ) (E a residual : ℕ → ℝ)
    {d initial : ℝ} (N : ℕ) (hd : 0 ≤ d) (hInitial : 0 ≤ initial) (hE₀ : E 0 ≤ initial)
    (ha : ∀ n < N, 0 ≤ a n) (hr : ∀ n < N, 0 ≤ residual n)
    (hRec : ∀ n < N, E (n+1) ≤ (1+2*a n*d)*E n+residual n)
    (hc : ∀ i, 0 ≤ c i) (hAward : ∀ i j, |award i j| ≤ c i)
    (hNorm : (∑ i,c i) ≤ 1) (hError : ∀ i, (∑ j,|z i j-trial i j|) ≤ E N) :
    |(∑ i,∑ j,award i j*z i j)-(∑ i,∑ j,award i j*trial i j)| ≤
      calibratedTreeDefectBudget d initial a residual N := by
  let B := calibratedTreeDefectBudget d initial a residual
  have hB (n : ℕ) : n ≤ N → 0 ≤ B n ∧ E n ≤ B n := by
    induction n with
    | zero => exact fun _ => ⟨hInitial,hE₀⟩
    | succ n ih =>
      intro hn
      have hn' : n < N := by omega
      obtain ⟨hB₀,hEB⟩ := ih hn'.le
      have hCoeff : 0 ≤ 1+2*a n*d := by have := ha n hn'; positivity
      change 0 ≤ (1+2*a n*d)*B n+residual n ∧ E (n+1) ≤ (1+2*a n*d)*B n+residual n
      exact ⟨add_nonneg (mul_nonneg hCoeff hB₀) (hr n hn'),
        (hRec n hn').trans (add_le_add (mul_le_mul_of_nonneg_left hEB hCoeff) le_rfl)⟩
  exact abs_calibratedTree_terminal_price_defect_le z trial award c (hB N le_rfl).1 hc hAward hNorm
    (fun i => (hError i).trans (hB N le_rfl).2)

end DufetelleMath.MathematicalFinance
