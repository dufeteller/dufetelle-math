/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! Exact positive forward substitution in the adaptive diffusion
calendar. -/

open Real Set Filter
open scoped BigOperators Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A diagonal diffusion quote as a function of the current
leverage, with earlier calibrated contributions collected in a. -/
noncomputable def adaptiveDiffusionQuoteRow (a B C x : ℝ) : ℝ :=
  x*(a+B*x+C*Real.sqrt x)

/-- The diagonal quote derivative is everywhere at least the direct
linear coefficient on the positive leverage chart. -/
theorem adaptiveDiffusionQuoteRow_hasDerivAt {a B C x : ℝ} (hx : 0 < x) :
    HasDerivAt (adaptiveDiffusionQuoteRow a B C) (a+2*B*x+(3/2)*C*Real.sqrt x) x := by
  have h := (hasDerivAt_id x).mul
    ((((hasDerivAt_id x).const_mul B).const_add a).add
      (((hasDerivAt_id x).sqrt hx.ne').const_mul C))
  convert h using 1
  · rfl
  · simp only [id_eq,one_mul,mul_one,Pi.add_apply]
    have hS : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have he : Real.sqrt x^2 = x := Real.sq_sqrt hx.le
    field_simp [hS]
    nlinarith only [congrArg (fun y => C*y) he]

/-- Increasing a positive leverage increases the diagonal market row
by at least the direct coefficient times the change. -/
theorem adaptiveDiffusionQuoteRow_secant_le {a B C x y : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : 0 ≤ x) (hxy : x ≤ y) :
    a*(y-x) ≤ adaptiveDiffusionQuoteRow a B C y-adaptiveDiffusionQuoteRow a B C x := by
  have hy := hx.trans hxy
  have hB' := mul_le_mul_of_nonneg_left (mul_le_mul hxy hxy hx hy) hB
  have hC' := mul_le_mul_of_nonneg_left
    (mul_le_mul hxy (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _) hy) hC
  dsimp only [adaptiveDiffusionQuoteRow]
  nlinarith only [hB',hC']

/-- Direct diagonal monotonicity controls the difference of two
roots when both the target and the accumulated contribution have
changed. -/
theorem adaptiveDiffusionQuoteRow_root_difference {a a' B C d d' x y : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : adaptiveDiffusionQuoteRow a B C x = d)
    (hY : adaptiveDiffusionQuoteRow a' B C y = d') :
    |x-y| ≤ (|d-d'|+|a-a'| * y)/a := by
  have hSec : a*|x-y| ≤ |adaptiveDiffusionQuoteRow a B C x-adaptiveDiffusionQuoteRow a B C y| := by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_sub_comm]
      calc
        a*(-(x-y)) = a*(y-x) := by ring
        _ ≤ _ := (adaptiveDiffusionQuoteRow_secant_le (a := a) hB hC hx h).trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (adaptiveDiffusionQuoteRow_secant_le (a := a) hB hC hy h).trans (le_abs_self _)
  have hDelta : adaptiveDiffusionQuoteRow a B C y = d'+(a-a')*y := by
    rw [← hY]
    unfold adaptiveDiffusionQuoteRow
    ring
  rw [hX,hDelta,sub_add_eq_sub_sub] at hSec
  have hSum := hSec.trans (abs_sub (d-d') ((a-a')*y))
  rw [abs_mul,abs_of_nonneg hy] at hSum
  exact (le_div_iff₀ ha).2 (by simpa only [mul_comm] using hSum)
/-- The positive root depends continuously on its accumulated
coefficient and its quote target. -/
theorem tendsto_adaptiveDiffusionQuoteRow_root {Ω : Type*} {l : Filter Ω}
    {a d x : Ω → ℝ} {a₀ d₀ x₀ B C : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (hd : Tendsto d l (𝓝 d₀)) (ha₀ : 0 < a₀)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hx₀ : 0 ≤ x₀)
    (hX : ∀ᶠ ω in l, 0 ≤ x ω ∧ adaptiveDiffusionQuoteRow (a ω) B C (x ω) = d ω)
    (hX₀ : adaptiveDiffusionQuoteRow a₀ B C x₀ = d₀) :
    Tendsto x l (𝓝 x₀) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have hBound : Tendsto (fun ω => (|d ω-d₀|+|a ω-a₀| * x₀)/(a ω)) l (𝓝 0) := by
    have hD := (hd.sub (tendsto_const_nhds (x := d₀))).abs
    have hA := (ha.sub (tendsto_const_nhds (x := a₀))).abs
    have h := (hD.add (hA.mul_const x₀)).div ha ha₀.ne'
    simp only [sub_self,abs_zero,zero_mul,add_zero,zero_div] at h
    exact h
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hBound
  filter_upwards [hX,ha.eventually_const_lt ha₀] with ω hw hPos
  rw [Real.dist_eq]
  exact adaptiveDiffusionQuoteRow_root_difference hPos hB hC hw.1 hx₀ hw.2 hX₀

/-- Each positive quote target has exactly one positive leverage on
a nonnegative quadratic and square-root diagonal. -/
theorem existsUnique_adaptiveDiffusionQuoteRow_solution {a B C d : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 < d) :
    ∃! x : {x : ℝ // 0 < x}, adaptiveDiffusionQuoteRow a B C x = d := by
  let q := adaptiveDiffusionQuoteRow a B C
  let b := d/a+1
  have hb : 0 < b := by dsimp only [b]; positivity
  have hq₀ : q 0 = 0 := by simp [q,adaptiveDiffusionQuoteRow]
  have hqB : d < q b := by
    have h := adaptiveDiffusionQuoteRow_secant_le (a := a) hB hC (x := 0) (le_refl _) hb.le
    change a*(b-0) ≤ q b-q 0 at h
    rw [hq₀,sub_zero,sub_zero] at h
    have hEq : a*b = d+a := by
      dsimp only [b]
      field_simp [ha.ne']
    linarith only [h,hEq,ha]
  have hqC : Continuous q := by
    unfold q adaptiveDiffusionQuoteRow
    fun_prop
  obtain ⟨x,hx,hqx⟩ :=
    intermediate_value_Icc hb.le hqC.continuousOn (show d ∈ Icc (q 0) (q b) by rw [hq₀]; exact ⟨hd.le,hqB.le⟩)
  have hx₀ : 0 < x := by
    refine lt_of_le_of_ne hx.1 ?_
    intro he
    rw [← he,hq₀] at hqx
    exact hd.ne' hqx.symm
  refine ⟨⟨x,hx₀⟩,hqx,?_⟩
  intro y hy
  change q y = d at hy
  apply Subtype.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := adaptiveDiffusionQuoteRow_secant_le (a := a) hB hC y.property.le h.le
    change a*(x-y.val) ≤ q x-q y at hs
    rw [hqx,hy,sub_self] at hs
    exact (not_le_of_gt (mul_pos ha (sub_pos.mpr h))) hs
  · have hs := adaptiveDiffusionQuoteRow_secant_le (a := a) hB hC hx₀.le h.le
    change a*(y.val-x) ≤ q y-q x at hs
    rw [hy,hqx,sub_self] at hs
    exact (not_le_of_gt (mul_pos ha (sub_pos.mpr h))) hs

/-- Exact positive forward substitution for the finite adaptive
calendar. The coefficient from earlier cells is included in a and
can be any nonnegative addition to a strictly positive direct
coefficient. -/
theorem existsUnique_adaptiveDiffusionCalendar {n : ℕ}
    (a : (j : Fin n) → ({i : Fin n // i < j} → {x : ℝ // 0 < x}) → ℝ)
    (B C d : Fin n → ℝ)
    (ha : ∀ j past, 0 < a j past) (hB : ∀ j, 0 ≤ B j)
    (hC : ∀ j, 0 ≤ C j) (hd : ∀ j, 0 < d j) :
    ∃! b : Fin n → {x : ℝ // 0 < x},
      ∀ j, adaptiveDiffusionQuoteRow (a j (fun i => b i.val)) (B j) (C j) (b j) = d j := by
  have hRoot (j : Fin n) (past : {i : Fin n // i < j} → {x : ℝ // 0 < x}) :=
    existsUnique_adaptiveDiffusionQuoteRow_solution (ha j past) (hB j) (hC j) (hd j)
  choose root hValue hUnique using hRoot
  let wf : WellFounded ((· < ·) : Fin n → Fin n → Prop) := wellFounded_lt
  let b := WellFounded.fix wf fun j past => root j (fun i => past i.val i.property)
  have hFix (j : Fin n) : b j = root j (fun i => b i.val) := WellFounded.fix_eq wf _ j
  have hSol (j : Fin n) : adaptiveDiffusionQuoteRow (a j (fun i => b i.val)) (B j) (C j) (b j) = d j := by
    calc
      _ = adaptiveDiffusionQuoteRow (a j (fun i => b i.val)) (B j) (C j)
          (root j (fun i => b i.val)) :=
        congrArg (fun z : {x : ℝ // 0 < x} =>
          adaptiveDiffusionQuoteRow (a j (fun i => b i.val)) (B j) (C j) z) (hFix j)
      _ = _ := hValue j _
  refine ⟨b,hSol,?_⟩
  intro q hq
  funext j
  induction j using wf.induction with
  | h j ih =>
    have hPast : (fun i : {i : Fin n // i < j} => q i.val) = fun i => b i.val := by
      funext i
      exact ih i.val i.property
    exact (hUnique j (fun i => b i.val) (q j) (hPast ▸ hq j)).trans (hFix j).symm

/-- For continuous strictly positive quote paths, positive
substitution produces a continuous leverage path. -/
theorem exists_continuous_adaptiveDiffusionCalendar {n : ℕ} {Ω : Type*} [TopologicalSpace Ω]
    {S : Set Ω}
    (a : (j : Fin n) → ({i : Fin n // i < j} → {x : ℝ // 0 < x}) → ℝ)
    (B C : Fin n → ℝ) (d : Ω → Fin n → ℝ)
    (ha : ∀ j past, 0 < a j past) (hContA : ∀ j, Continuous (a j))
    (hB : ∀ j, 0 ≤ B j) (hC : ∀ j, 0 ≤ C j)
    (hd : ∀ u ∈ S, ∀ j, 0 < d u j) (hD : ContinuousOn d S) :
    ∃ b : Ω → Fin n → {x : ℝ // 0 < x}, ContinuousOn b S ∧
      ∀ u ∈ S, ∀ j, adaptiveDiffusionQuoteRow (a j (fun i => b u i.val)) (B j) (C j) (b u j) = d u j := by
  classical
  have h (u : S) := (existsUnique_adaptiveDiffusionCalendar a B C (d u.val) ha hB hC (hd u.val u.property)).exists
  choose b₀ hb₀ using h
  let b := fun u : Ω => if hu : u ∈ S then b₀ ⟨u,hu⟩ else fun _ => ⟨1,zero_lt_one⟩
  have hLaw (u : Ω) (hu : u ∈ S) (j : Fin n) :
      adaptiveDiffusionQuoteRow (a j (fun i => b u i.val)) (B j) (C j) (b u j) = d u j := by
    simpa [b,hu] using hb₀ ⟨u,hu⟩ j
  refine ⟨b,continuousOn_pi.2 ?_,hLaw⟩
  intro j
  let wf : WellFounded ((· < ·) : Fin n → Fin n → Prop) := wellFounded_lt
  induction j using wf.induction with
  | h j ih =>
    have hPast : ContinuousOn (fun u => fun i : {i : Fin n // i < j} => b u i.val) S :=
      continuousOn_pi.2 fun i => ih i.val i.property
    intro u hu
    apply tendsto_subtype_rng.2
    have hA := (hContA j).continuousAt.comp_continuousWithinAt (hPast u hu)
    apply tendsto_adaptiveDiffusionQuoteRow_root hA ((continuousOn_pi.1 hD j) u hu)
      (ha j _) (hB j) (hC j) (b u j).property.le
    · filter_upwards [eventually_mem_nhdsWithin] with v hv
      exact ⟨(b v j).property.le,hLaw v hv j⟩
    · exact hLaw u hu j

/-- The integrated nonnegative diffusion kernels satisfy the
abstract substitution hypotheses using their earlier-time terms.
Every positive tabulated target has a unique positive leverage. -/
theorem existsUnique_adaptiveDiffusionCalendar_of_nonneg_kernels {n : ℕ}
    (A Bdiag Cdiag d : Fin n → ℝ)
    (B C : (j : Fin n) → {i : Fin n // i < j} → ℝ)
    (hA : ∀ j, 0 < A j) (hBd : ∀ j, 0 ≤ Bdiag j) (hCd : ∀ j, 0 ≤ Cdiag j)
    (hB : ∀ j i, 0 ≤ B j i) (hC : ∀ j i, 0 ≤ C j i) (hd : ∀ j, 0 < d j) :
    ∃! b : Fin n → {x : ℝ // 0 < x},
      ∀ j, adaptiveDiffusionQuoteRow
        (A j+∑ i, (B j i*b i.val+C j i*Real.sqrt (b i.val)))
        (Bdiag j) (Cdiag j) (b j) = d j := by
  let a (j : Fin n) (past : {i : Fin n // i < j} → {x : ℝ // 0 < x}) :=
    A j+∑ i, (B j i*(past i : ℝ)+C j i*Real.sqrt (past i))
  refine existsUnique_adaptiveDiffusionCalendar a Bdiag Cdiag d ?_ hBd hCd hd
  intro j past
  exact add_pos_of_pos_of_nonneg (hA j) (Finset.sum_nonneg fun i _ =>
    add_nonneg (mul_nonneg (hB j i) (past i).property.le)
      (mul_nonneg (hC j i) (Real.sqrt_nonneg _)))

end DufetelleMath.MathematicalFinance
