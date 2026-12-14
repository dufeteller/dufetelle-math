import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! No-exit bound for the observed relative quote shock. -/

open Real Set
open scoped BigOperators

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A continuous relative-leverage path from zero stays within the
band if the radius bound within the band is strictly smaller than
the first exit threshold. -/
theorem norm_observedShock_path_le_of_radius {E : Type*} [NormedAddCommGroup E]
    (t : ℝ → E) {q S c : ℝ} (hq : q < 1) (hS : 0 ≤ S)
    (hc : S/(1-q) < c)
    (ht : ContinuousOn t (Icc 0 1)) (ht0 : t 0 = 0)
    (hLocal : ∀ u ∈ Icc (0:ℝ) 1, ‖t u‖ ≤ c → ‖t u‖ ≤ S+q*‖t u‖) :
    ∀ u ∈ Icc (0:ℝ) 1, ‖t u‖ ≤ S/(1-q) := by
  let r := S/(1-q)
  have hq' : 0 < 1-q := sub_pos.mpr hq
  have hr : 0 ≤ r := div_nonneg hS hq'.le
  have hNonexit (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ‖t u‖ < c := by
    by_contra! he
    have hNorm : ContinuousOn (fun v => ‖t v‖) (Icc 0 u) :=
      ht.norm.mono (Icc_subset_Icc le_rfl hu.2)
    have hBracket : c ∈ Icc ‖t 0‖ ‖t u‖ := by
      rw [ht0,norm_zero]
      exact ⟨hr.trans hc.le,he⟩
    obtain ⟨v,hv,hEq⟩ := intermediate_value_Icc hu.1 hNorm hBracket
    have hV : v ∈ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hu.2 hv
    have h := hLocal v hV hEq.le
    change ‖t v‖ = c at hEq
    rw [hEq] at h
    have hC : S < c*(1-q) := (div_lt_iff₀ hq').mp hc
    nlinarith only [h,hC]
  intro u hu
  have h := hLocal u hu (hNonexit u hu).le
  apply (le_div_iff₀ hq').2
  nlinarith only [h]

/-- The coefficients in the exact relative market equation are
dominated by their inverse-square-root majorants on the proposed
band. -/
theorem norm_observedShock_le_of_normalized_rows {ι : Type*} [Fintype ι]
    (I : ι → Finset ι) (B C : ι → ι → ℝ) (t s : ι → ℝ) {c M u : ℝ}
    (hc : c < 1) (hM : 0 ≤ M) (hu : u ∈ Icc (0:ℝ) 1) (ht : ‖t‖ ≤ c)
    (hB : ∀ j i, i ∈ I j → 0 ≤ B j i) (hC : ∀ j i, i ∈ I j → 0 ≤ C j i)
    (hRow : ∀ j, (∑ i ∈ I j, (B j i+C j i/(1+Real.sqrt (1-c)))) ≤ M)
    (hEq : ∀ j, u*s j = t j+(1+t j)*
      (∑ i ∈ I j, (B j i+C j i/(1+Real.sqrt (1+t i)))*t i)) :
    ‖t‖ ≤ ‖s‖+((1+c)*M)*‖t‖ := by
  have hc₀ := (norm_nonneg t).trans ht
  have hAt (i : ι) : |t i| ≤ ‖t‖ := norm_le_pi_norm t i
  have hLow (i : ι) : 1-c ≤ 1+t i := by linarith only [(abs_le.mp ((hAt i).trans ht)).1]
  have hHigh (i : ι) : |1+t i| ≤ 1+c :=
    (abs_add_le _ _).trans (by rw [abs_one]; exact add_le_add le_rfl ((hAt i).trans ht))
  have hF (j i : ι) (hi : i ∈ I j) :
      |B j i+C j i/(1+Real.sqrt (1+t i))| ≤ B j i+C j i/(1+Real.sqrt (1-c)) := by
    rw [abs_of_nonneg (add_nonneg (hB j i hi) (div_nonneg (hC j i hi) (by positivity)))]
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_left (hC j i hi) (by positivity)
      (add_le_add le_rfl (Real.sqrt_le_sqrt (hLow i)))
  have hR (j : ι) : |∑ i ∈ I j, (B j i+C j i/(1+Real.sqrt (1+t i)))*t i| ≤ M*‖t‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    calc
      _ ≤ ∑ i ∈ I j, (B j i+C j i/(1+Real.sqrt (1-c)))*‖t‖ :=
        Finset.sum_le_sum fun i hi => mul_le_mul (hF j i hi) (hAt i) (abs_nonneg _)
          (add_nonneg (hB j i hi) (div_nonneg (hC j i hi) (by positivity)))
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hRow j) (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  change |t j| ≤ _
  have h := hEq j
  have he : t j = u*s j-(1+t j)*∑ i ∈ I j, (B j i+C j i/(1+Real.sqrt (1+t i)))*t i :=
    eq_sub_iff_add_eq.mpr h.symm
  conv_lhs => rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul u,abs_mul (1+t j),abs_of_nonneg hu.1]
  have hLeft : u*|s j| ≤ ‖s‖ := by
    calc
      _ ≤ 1*|s j| := mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)
      _ ≤ _ := by simpa only [one_mul,Real.norm_eq_abs] using norm_le_pi_norm s j
  exact (add_le_add hLeft (mul_le_mul (hHigh j) (hR j) (abs_nonneg _) (by positivity))).trans_eq (by ring)

/-- Positive forward substitution for a strictly lower triangular
comparison system yields its nonnegative inverse rows and a
componentwise domination bound. -/
theorem exists_observedShock_positive_substitution {n : ℕ}
    (d : Fin n → ℝ) (E : (j : Fin n) → {i : Fin n // i < j} → ℝ)
    (hd : ∀ j, 0 < d j) (hE : ∀ j i, 0 ≤ E j i) :
    ∃ U : Fin n → Fin n → ℝ, (∀ j k, 0 ≤ U j k) ∧
      (∀ j k, d j*U j k-(∑ i, E j i*U i.val k) = if j=k then 1 else 0) ∧
      ∀ (v s : Fin n → ℝ),
        (∀ j, d j*v j ≤ s j+∑ i, E j i*v i.val) →
          ∀ j, v j ≤ ∑ k, U j k*s k := by
  let wf : WellFounded ((· < ·) : Fin n → Fin n → Prop) := wellFounded_lt
  let U := WellFounded.fix wf fun j (prev : ∀ i, i < j → Fin n → ℝ) k =>
    ((if j = k then 1 else 0)+∑ i : {i : Fin n // i < j}, E j i*prev i.val i.property k)/d j
  have hRec (j k : Fin n) :
      U j k = ((if j=k then 1 else 0)+∑ i, E j i*U i.val k)/d j := by
    have h : U j = fun k => ((if j=k then 1 else 0)+∑ i, E j i*U i.val k)/d j :=
      WellFounded.fix_eq wf _ j
    exact congrFun h k
  have hSolve (j k : Fin n) :
      d j*U j k = (if j=k then 1 else 0)+∑ i, E j i*U i.val k := by
    rw [hRec,mul_comm,(div_mul_cancel₀ _ (hd j).ne')]
  have hNonneg (j : Fin n) : ∀ k, 0 ≤ U j k := by
    induction j using wf.induction with
    | h j ih =>
      intro k
      rw [hRec]
      apply div_nonneg _ (hd j).le
      exact add_nonneg (by split <;> norm_num)
        (Finset.sum_nonneg fun i _ => mul_nonneg (hE j i) (ih i.val i.property k))
  refine ⟨U, hNonneg, fun j k => sub_eq_iff_eq_add.mpr (hSolve j k), ?_⟩
  intro v s hRow j
  have hDot (l : Fin n) :
      d l*(∑ k, U l k*s k) = s l+∑ i, E l i*(∑ k, U i.val k*s k) := by
    calc
      _ = ∑ k, (d l*U l k)*s k := by simp only [Finset.mul_sum,mul_assoc]
      _ = s l+∑ i, E l i*(∑ k, U i.val k*s k) := by
        simp only [hSolve,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
          Finset.mem_univ,ite_true,Finset.mul_sum,Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  induction j using wf.induction with
  | h j ih =>
    apply le_of_mul_le_mul_left _ (hd j)
    calc
      _ ≤ s j+∑ i, E j i*v i.val := hRow j
      _ ≤ s j+∑ i, E j i*(∑ k, U i.val k*s k) :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih i.val i.property) (hE j i))
      _ = _ := (hDot j).symm

end DufetelleMath.MathematicalFinance
