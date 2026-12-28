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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The exact recalibrated tree likelihood, its derivative and its pathwise price bounds. -/

open Filter Finset
open scoped BigOperators Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The relative change in a calibrated movement probability when a fibre
is reweighted by the likelihood ratio of the incoming law. -/
def calibratedTreeRelativeMove {𝕜 : Type*} [Field 𝕜] (k T S : 𝕜) : 𝕜 :=
  k+(1+k)*(T-S)/S

/-- The transition budget of Proposition 20.1. -/
def calibratedTreeStepBudget {𝕜 : Type*} [Field 𝕜] (d K D : 𝕜) : 𝕜 := K+(1+K)*d*D/(1-D)

/-- The path likelihood and tangent remainder budgets after one step. -/
def calibratedTreeBoundsStep {𝕜 : Type*} [Field 𝕜] (d K : 𝕜) (bounds : 𝕜 × 𝕜) : 𝕜 × 𝕜 :=
  let (D,R) := bounds
  let C := calibratedTreeStepBudget d K D
  (D+(1+D)*C,(1+d)*R+d*D*(K+D)/(1-D)+D*C)

private theorem abs_weightedAverage_le {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hOne : ∑ i,w i = 1)
    {B : ℝ} (hB : ∀ i, |f i| ≤ B) :
    |∑ i,w i*f i| ≤ B := by
  calc
    _ ≤ ∑ i,|w i*f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,w i*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hB i) (hw i)
    _ = _ := by rw [← Finset.sum_mul,hOne,one_mul]

/-- The exact and linearized relative movement changes have the
one-step bounds of Proposition 20.1 on each finite conditional fibre. -/
theorem calibratedTree_relativeMove_bounds {ι : Type*} [Fintype ι]
    (w m L t : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 ≤ m i)
    (hOne : ∑ i,w i = 1) (hMean : ∑ i,w i*m i = 1)
    {d k K D R : ℝ} (hd : 0 ≤ d) (hD : D < 1)
    (hmB : ∀ i, |1-m i| ≤ d) (hk : |k| ≤ K)
    (hL : ∀ i, |L i-1| ≤ D) (ht : ∀ i, |L i-1-t i| ≤ R) :
    let T := ∑ i,w i*L i
    let S := ∑ i,(w i*m i)*L i
    let c := calibratedTreeRelativeMove k T S
    let ℓ := k+∑ i,w i*((1-m i)*t i)
    1-D ≤ S ∧ |c| ≤ calibratedTreeStepBudget d K D ∧
      |c-ℓ| ≤ d*R+d*D*(K+D)/(1-D) := by
  intro T S c ℓ
  have hS₀ : |S-1| ≤ D := by
    have he : S-1 = ∑ i,(w i*m i)*(L i-1) := by
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hMean,S]
    rw [he]
    exact abs_weightedAverage_le (fun i => w i*m i) (fun i => L i-1)
      (fun i => mul_nonneg (hw i) (hm i)) hMean hL
  have hS : 1-D ≤ S := by linarith only [(abs_le.mp hS₀).1]
  have hDen : 0 < 1-D := sub_pos.mpr hD
  have hSpos : 0 < S := hDen.trans_le hS
  have hU : T-S = ∑ i,w i*((1-m i)*(L i-1)) := by
    simp only [sub_mul,one_mul,mul_sub,Finset.sum_sub_distrib,← mul_assoc,T,S]
    simp only [mul_one,hOne,hMean,sub_self,sub_zero]
  have hU₀ : |T-S| ≤ d*D := by
    rw [hU]
    exact abs_weightedAverage_le w (fun i => (1-m i)*(L i-1)) hw hOne (fun i => by
      rw [abs_mul]
      exact mul_le_mul (hmB i) (hL i) (abs_nonneg _) hd)
  let l := ∑ i,w i*((1-m i)*t i)
  have hU₁ : |(T-S)-l| ≤ d*R := by
    have he : (T-S)-l = ∑ i,w i*((1-m i)*(L i-1-t i)) := by
      rw [hU]
      simp only [l,mul_sub,Finset.sum_sub_distrib]
    rw [he]
    exact abs_weightedAverage_le w (fun i => (1-m i)*(L i-1-t i)) hw hOne (fun i => by
      rw [abs_mul]
      exact mul_le_mul (hmB i) (ht i) (abs_nonneg _) hd)
  have hK : 0 ≤ K := (abs_nonneg k).trans hk
  have hD₀ : 0 ≤ D := (abs_nonneg (S-1)).trans hS₀
  have hV : |T-S|/S ≤ d*D/(1-D) :=
    div_le_div₀ (mul_nonneg hd hD₀) hU₀ hDen hS
  have hV₀ : 0 ≤ |T-S|/S := by positivity
  have hC : |c| ≤ calibratedTreeStepBudget d K D := by
    dsimp only [c,calibratedTreeRelativeMove,calibratedTreeStepBudget]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_mul,abs_of_pos hSpos]
    have hOneK : |1+k| ≤ 1+K :=
      (abs_add_le _ _).trans (by simpa only [abs_one] using add_le_add (le_refl (1 : ℝ)) hk)
    have h := mul_le_mul hOneK hV hV₀ (by positivity)
    calc
      _ = |k|+|1+k| * (|T-S|/S) := by ring
      _ ≤ K+(1+K)*(d*D/(1-D)) := add_le_add hk h
      _ = _ := by ring
  have he : c-ℓ = (T-S-l)+(k-(S-1))*(T-S)/S := by
    dsimp only [c,ℓ,l,calibratedTreeRelativeMove]
    field_simp [hSpos.ne']
    ring
  refine ⟨hS,hC,?_⟩
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_mul,abs_of_pos hSpos]
  have hKS : |k-(S-1)| ≤ K+D := (abs_sub _ _).trans (add_le_add hk hS₀)
  calc
    _ = |T-S-l|+|k-(S-1)| * (|T-S|/S) := by ring
    _ ≤ d*R+(K+D)*(d*D/(1-D)) :=
      add_le_add hU₁ (mul_le_mul hKS hV hV₀ (add_nonneg hK hD₀))
    _ = _ := by ring

/-- A single update propagates both pathwise envelopes with the scalar
recurrence of Proposition 20.1. -/
theorem calibratedTree_likelihood_step
    {d K D R L t g c ℓ : ℝ} (hd : 0 ≤ d) (hK : 0 ≤ K) (hD₀ : 0 ≤ D) (hD : D < 1)
    (hg : |g| ≤ 1) (hL : |L-1| ≤ D) (ht : |L-1-t| ≤ R)
    (hc : |c| ≤ calibratedTreeStepBudget d K D)
    (hMix : |c-ℓ| ≤ d*R+d*D*(K+D)/(1-D)) :
    let next := calibratedTreeBoundsStep d K (D,R)
    |L*(1+g*c)-1| ≤ next.1 ∧ |L*(1+g*c)-1-(t+g*ℓ)| ≤ next.2 := by
  intro next
  let C := calibratedTreeStepBudget d K D
  have hC : 0 ≤ C := by dsimp only [C,calibratedTreeStepBudget]; positivity
  have hgc : |g*c| ≤ C := by
    rw [abs_mul]
    exact (mul_le_mul hg hc (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hL₀ : |L| ≤ 1+D := by
    have h := abs_add_le (L-1) (1 : ℝ)
    rw [sub_add_cancel,abs_one] at h
    linarith only [h,hL]
  constructor
  · rw [show L*(1+g*c)-1 = (L-1)+L*(g*c) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add hL (mul_le_mul hL₀ hgc (abs_nonneg _) (by positivity))
  · rw [show L*(1+g*c)-1-(t+g*ℓ) = (L-1-t)+g*(c-ℓ)+(L-1)*(g*c) by ring]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := (mul_le_mul hg hMix (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h₂ := mul_le_mul hL hgc (abs_nonneg _) hD₀
    refine (add_le_add (add_le_add ht h₁) h₂).trans_eq ?_
    dsimp only [next,calibratedTreeBoundsStep,C]
    ring


/-- The pathwise envelopes start at zero and are propagated using the
relative movement bounds of the input scenario. -/
def calibratedTreeBounds {𝕜 : Type*} [Field 𝕜] (d : 𝕜) (K : ℕ → 𝕜) : ℕ → 𝕜 × 𝕜
  | 0 => (0,0)
  | n+1 => calibratedTreeBoundsStep d (K n) (calibratedTreeBounds d K n)

/-- The finite fibre estimates propagate to the exact likelihood and its
first variation on all paths up to the certified horizon. -/
theorem calibratedTree_likelihood_bounds
    {Ω : Type*} [Fintype Ω]
    (N : ℕ) (d : ℝ) (K : ℕ → ℝ) (hd : 0 ≤ d) (hK : ∀ n, 0 ≤ K n)
    (w : ℕ → Ω → Ω → ℝ) (m L t k g : ℕ → Ω → ℝ)
    (hw : ∀ n x y, 0 ≤ w n x y) (hm : ∀ n x, 0 ≤ m n x)
    (hOne : ∀ n x, ∑ y,w n x y = 1)
    (hMean : ∀ n x, ∑ y,w n x y*m n y = 1)
    (hmB : ∀ n x, |1-m n x| ≤ d) (hk : ∀ n < N, ∀ x, |k n x| ≤ K n) (hg : ∀ n x, |g n x| ≤ 1)
    (hL₀ : ∀ x, L 0 x = 1) (ht₀ : ∀ x, t 0 x = 0) :
    let T := fun n x => ∑ y,w n x y*L n y
    let S := fun n x => ∑ y,(w n x y*m n y)*L n y
    (∀ n < N, ∀ x, L (n+1) x = L n x*(1+g n x*calibratedTreeRelativeMove (k n x) (T n x) (S n x))) →
    (∀ n < N, ∀ x, t (n+1) x = t n x+g n x*(k n x+∑ y,w n x y*((1-m n y)*t n y))) →
    (∀ n < N, (calibratedTreeBounds d K n).1 < 1) →
    ∀ n ≤ N, ∀ x, |L n x-1| ≤ (calibratedTreeBounds d K n).1 ∧
      |L n x-1-t n x| ≤ (calibratedTreeBounds d K n).2 := by
  intro T S hL ht hD n hn
  induction n with
  | zero =>
    intro x
    simp only [hL₀,ht₀,calibratedTreeBounds,sub_self,abs_zero,le_refl,and_self]
  | succ n ih =>
    have hn' : n < N := hn
    have hPrev := ih hn'.le
    intro x
    let B := calibratedTreeBounds d K n
    have hB₀ : 0 ≤ B.1 := (abs_nonneg _).trans (hPrev x).1
    have hB₁ : B.1 < 1 := hD n hn'
    obtain ⟨_,hc,hCℓ⟩ := calibratedTree_relativeMove_bounds (w n x) (m n) (L n) (t n)
      (hw n x) (hm n) (hOne n x) (hMean n x) hd hB₁ (hmB n) (hk n hn' x)
        (fun y => (hPrev y).1) (fun y => (hPrev y).2)
    rw [hL n hn' x,ht n hn' x]
    exact calibratedTree_likelihood_step hd (hK n) hB₀ hB₁ (hg n x) (hPrev x).1 (hPrev x).2 hc hCℓ

/-- An envelope for the path likelihood remainder controls the updated
price of any real payoff by its absolute value under the reference law. -/
theorem abs_calibratedTree_tangent_price_error_le
    {Ω : Type*} [Fintype Ω] (w payoff L t : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) {R : ℝ}
    (hR : ∀ x, |L x-1-t x| ≤ R) :
    |(∑ x,w x*payoff x*L x)-(∑ x,w x*payoff x)-(∑ x,w x*payoff x*t x)| ≤
      R*(∑ x,w x* |payoff x|) := by
  have h : (∑ x,w x*payoff x*L x)-(∑ x,w x*payoff x)-(∑ x,w x*payoff x*t x) =
      ∑ x,w x*payoff x*(L x-1-t x) := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  rw [h]
  calc
    _ ≤ ∑ x,|w x*payoff x*(L x-1-t x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x,R*(w x* |payoff x|) := by
      apply Finset.sum_le_sum
      intro x _
      simp only [abs_mul,abs_of_nonneg (hw x)]
      exact (mul_le_mul_of_nonneg_left (hR x) (mul_nonneg (hw x) (abs_nonneg _))).trans_eq (mul_comm _ _)
    _ = _ := by rw [Finset.mul_sum]

/-- At fixed positive reference movement probability the likelihood
factor is affine in its relative change, for movement and for holding. -/
theorem calibratedTree_transition_likelihood {J c : ℝ} (hJ : 0 < J) (hJ₁ : J < 1) :
    J*(1+c)/J = 1+c ∧
      (1-J*(1+c))/(1-J) = 1+(-(J/(1-J)))*c := by
  constructor
  · field_simp [hJ.ne']
  · field_simp [(sub_pos.mpr hJ₁).ne']
    ring

/-- The prescribed up and down probabilities make the movement
kernel a martingale in spot. -/
theorem calibratedTree_spot_movement_mean :
    (16/33 : ℝ)*(17/16)+(17/33)*(16/17) = 1 := by norm_num

/-- The conditional mean on a fibre changes by `S/T`, giving the exact
relative change of the movement probability in Proposition 20.1. -/
theorem calibratedTree_move_ratio
    {a v M k T S : ℝ} (ha : a ≠ 0) (hv : v ≠ 0) (hM : M ≠ 0) (hS : S ≠ 0) :
    (a*(1+k)*v/(M*S/T))/(a*v/M) = 1+calibratedTreeRelativeMove k T S := by
  dsimp only [calibratedTreeRelativeMove]
  field_simp [ha,hv,hM,hS]
  ring

/-- The profile range of §20.1 yields the fibre contrast `2/31` and
the unit envelope on the signed transition multiplier. -/
theorem calibratedTree_reference_contrast
    {v M : ℝ} (hv : v ∈ Set.Icc (31/32 : ℝ) (33/32)) (hM : M ∈ Set.Icc (31/32 : ℝ) (33/32)) :
    let m := v/M
    let J := m/4
    0 < m ∧ |1-m| ≤ 2/31 ∧ 0 < J ∧ J < 1/2 ∧ |-(J/(1-J))| ≤ 1 := by
  intro m J
  have hM₀ : 0 < M := (by norm_num : (0 : ℝ) < 31/32).trans_le hM.1
  have hm₀ : 0 < m := div_pos ((by norm_num : (0 : ℝ) < 31/32).trans_le hv.1) hM₀
  have hDiff : |M-v| ≤ 1/16 := by
    apply abs_le.mpr
    constructor <;> linarith only [hv.1,hv.2,hM.1,hM.2]
  have hm : |1-m| ≤ 2/31 := by
    dsimp only [m]
    rw [show 1-v/M = (M-v)/M by field_simp,abs_div,abs_of_pos hM₀]
    calc
      _ ≤ (1/16)/(31/32) :=
        div_le_div₀ (by norm_num) hDiff (by norm_num) hM.1
      _ = _ := by norm_num
  have hJ₀ : 0 < J := div_pos hm₀ (by norm_num)
  have hJ : J < 1/2 := by
    dsimp only [J]
    linarith only [(abs_le.mp hm).1]
  have hJ₁ : 0 < 1-J := by linarith only [hJ]
  refine ⟨hm₀,hm,hJ₀,hJ,?_⟩
  rw [abs_neg,abs_of_nonneg (div_nonneg hJ₀.le hJ₁.le),div_le_iff₀ hJ₁,one_mul]
  linarith only [hJ]

/-- The specific bounded factor profile of §20.1. -/
theorem calibratedTree_factor_profile_mem_Icc (y : ℝ) :
    1+y/(16*(1+y^2)) ∈ Set.Icc (31/32 : ℝ) (33/32) := by
  have hy : |y| ≤ (1+y^2)/2 := by
    have h := sq_nonneg (|y|-1)
    rw [sub_sq,sq_abs] at h
    linarith only [h]
  have hDen : 0 < 16*(1+y^2) := by positivity
  have hb : |y/(16*(1+y^2))| ≤ 1/32 := by
    rw [abs_div,abs_of_pos hDen,div_le_iff₀ hDen]
    exact hy.trans_eq (by ring)
  have h := abs_le.mp hb
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

/-- Differentiating the exact conditional movement ratio gives the
normalized fibre correction to the market shock. -/
theorem hasDerivAt_calibratedTree_relativeMove
    {ι : Type*} [Fintype ι] (w m t : ι → ℝ) (L : ℝ → ι → ℝ) (k : ℝ)
    (hOne : ∑ i,w i = 1) (hMean : ∑ i,w i*m i = 1)
    (hL : ∀ i, L 0 i = 1) (hD : ∀ i, HasDerivAt (fun s => L s i) (t i) 0) :
    let T := fun s => ∑ i,w i*L s i
    let S := fun s => ∑ i,w i*m i*L s i
    HasDerivAt (fun s => calibratedTreeRelativeMove (s*k) (T s) (S s))
      (k+∑ i,w i*((1-m i)*t i)) 0 := by
  intro T S
  have hT : T 0 = 1 := by simp only [T,hL,mul_one,hOne]
  have hS : S 0 = 1 := by simp only [S,hL,mul_one,hMean]
  have hT' : HasDerivAt T (∑ i,w i*t i) 0 :=
    HasDerivAt.fun_sum (fun i _ => (hD i).const_mul (w i))
  have hS' : HasDerivAt S (∑ i,w i*m i*t i) 0 :=
    HasDerivAt.fun_sum (fun i _ => (hD i).const_mul (w i*m i))
  have hK : HasDerivAt (fun s : ℝ => s*k) k 0 := by
    simpa only [id_eq,one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const k
  have hU := (hT'.sub hS').div hS' (by rw [hS]; exact one_ne_zero)
  have h := hK.add ((hK.const_add 1).mul hU)
  convert h using 1
  · funext s
    change calibratedTreeRelativeMove (s*k) (T s) (S s) = s*k+(1+s*k)*((T s-S s)/S s)
    dsimp only [calibratedTreeRelativeMove]
    ring
  · simp only [Pi.div_apply,Pi.sub_apply,hT,hS,zero_mul,add_zero,sub_self,one_pow,div_one,one_mul,
      mul_zero,sub_zero,zero_add,sub_mul,mul_sub,Finset.sum_sub_distrib,mul_assoc,mul_one]


/-- The tangent likelihood starts at zero. Its update uses the
first-order correction on the reference fibre. -/
noncomputable def calibratedTreeTangent {Ω : Type*} [Fintype Ω]
    (w : ℕ → Ω → Ω → ℝ) (m k g : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => calibratedTreeTangent w m k g n x+
      g n x*(k n x+∑ y,w n x y*((1-m n y)*calibratedTreeTangent w m k g n y))

/-- The exact tree recursion is differentiable in a market shock at the
reference, with the tangent likelihood given by the stated recursion. -/
theorem hasDerivAt_calibratedTree_likelihood
    {Ω : Type*} [Fintype Ω] (N : ℕ)
    (w : ℕ → Ω → Ω → ℝ) (m k g : ℕ → Ω → ℝ) (L : ℕ → ℝ → Ω → ℝ)
    (hOne : ∀ n x, ∑ y,w n x y = 1) (hMean : ∀ n x, ∑ y,w n x y*m n y = 1)
    (hL₀ : ∀ x, (fun u => L 0 u x) =ᶠ[𝓝 0] fun _ => 1) :
    let T := fun n x s => ∑ y,w n x y*L n s y
    let S := fun n x s => ∑ y,w n x y*m n y*L n s y
    (∀ n < N, ∀ x, (fun s => L (n+1) s x) =ᶠ[𝓝 0]
      fun s => L n s x*(1+g n x*calibratedTreeRelativeMove (s*k n x) (T n x s) (S n x s))) →
    ∀ n ≤ N, ∀ x, L n 0 x = 1 ∧
      HasDerivAt (fun s => L n s x) (calibratedTreeTangent w m k g n x) 0 := by
  intro T S he n hn
  induction n with
  | zero =>
    intro x
    exact ⟨(hL₀ x).self_of_nhds,(hasDerivAt_const 0 (1 : ℝ)).congr_of_eventuallyEq (hL₀ x)⟩
  | succ n ih =>
    have hn' : n < N := hn
    have hPrev := ih hn'.le
    intro x
    have hT : T n x 0 = 1 := by
      simp only [T,fun y => (hPrev y).1,mul_one,hOne]
    have hS : S n x 0 = 1 := by
      simp only [S,fun y => (hPrev y).1,mul_one,hMean]
    let C := fun s => calibratedTreeRelativeMove (s*k n x) (T n x s) (S n x s)
    have hc₀ : C 0 = 0 := by
      simp only [C,calibratedTreeRelativeMove,hT,hS,zero_mul,sub_self,mul_zero,zero_div,zero_add]
    have hStep := he n hn' x
    have hVal : L (n+1) 0 x = 1 := by
      have h := hStep.self_of_nhds
      change L (n+1) 0 x = L n 0 x*(1+g n x*C 0) at h
      simpa only [(hPrev x).1,hc₀,mul_zero,add_zero,mul_one] using h
    have hc := hasDerivAt_calibratedTree_relativeMove (w n x) (m n)
      (calibratedTreeTangent w m k g n) (L n) (k n x)
      (hOne n x) (hMean n x) (fun y => (hPrev y).1) (fun y => (hPrev y).2)
    change HasDerivAt C _ 0 at hc
    have hD := (hPrev x).2.mul ((hc.const_mul (g n x)).const_add 1)
    have hDer : HasDerivAt (fun s => L n s x*(1+g n x*C s))
        (calibratedTreeTangent w m k g (n+1) x) 0 := by
      change HasDerivAt ((fun s : ℝ => L n s x) * fun s => 1+g n x*C s) _ 0
      simpa only [Pi.mul_apply,(hPrev x).1,hc₀,mul_zero,add_zero,mul_one,one_mul,calibratedTreeTangent] using hD
    exact ⟨hVal,hDer.congr_of_eventuallyEq hStep⟩

end DufetelleMath.MathematicalFinance
