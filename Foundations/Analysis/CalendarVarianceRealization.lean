/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.CalendarVarianceJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-! Positive calendar extensions that realize the variance and leverage jets. -/

open Set Finset
open scoped ContDiff BigOperators PowerSeries

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The Taylor polynomial whose entries are unnormalized derivatives. -/
noncomputable def calendarTaylorPolynomial (N : ℕ) (jet : ℕ → ℝ) (h : ℝ) : ℝ :=
  ∑ j ∈ range (N+1), (jet j/(j.factorial : ℝ))*h^j

theorem contDiff_calendarTaylorPolynomial (N : ℕ) (jet : ℕ → ℝ) :
    ContDiff ℝ ∞ (calendarTaylorPolynomial N jet) := by
  let f := fun (j : ℕ) (h : ℝ) => (jet j/(j.factorial : ℝ))*h^j
  have hSmooth (j : ℕ) : ContDiff ℝ ∞ (f j) := contDiff_const.mul (contDiff_id.pow j)
  change ContDiff ℝ ∞ (fun h : ℝ => ∑ j ∈ range (N+1), f j h)
  simpa only [Finset.sum_apply] using
    (ContDiff.sum (s := range (N+1)) (fun j _ => hSmooth j))

theorem iteratedDeriv_calendarTaylorPolynomial_zero
    (N : ℕ) (jet : ℕ → ℝ) {k : ℕ} (hk : k ≤ N) :
    iteratedDeriv k (calendarTaylorPolynomial N jet) 0 = jet k := by
  let f := fun (j : ℕ) (h : ℝ) => (jet j/(j.factorial : ℝ))*h^j
  have hSmooth (j : ℕ) : ContDiff ℝ k (f j) :=
    contDiff_const.mul (contDiff_id.pow j)
  change iteratedDeriv k (fun h => ∑ j ∈ range (N+1), f j h) 0 = _
  rw [iteratedDeriv_fun_sum (fun j _ => (hSmooth j).contDiffAt)]
  have he (j : ℕ) : iteratedDeriv k (f j) 0 = if k = j then jet j else 0 := by
    have h := iteratedDeriv_const_mul_field (n := k) (x := (0 : ℝ))
      (jet j/(j.factorial : ℝ)) (fun h => h^j)
    change iteratedDeriv k (f j) 0 =
      (jet j/(j.factorial : ℝ))*iteratedDeriv k (fun h : ℝ => h^j) 0 at h
    rw [h,iteratedDeriv_fun_pow_zero]
    split_ifs
    · exact div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero j)
    · simp
  simp_rw [he]
  simp [Nat.lt_succ_iff.mpr hk]

/-- Exponentiating the cutoff calendar polynomial yields the global
positive extension used for positive-date jets in §48.2. -/
noncomputable def positiveCalendarVarianceExtension (N : ℕ) (χ : ℝ → ℝ)
    (jet : ℕ → ℝ → ℝ) (h x : ℝ) : ℝ :=
  Real.exp (calendarTaylorPolynomial N (fun j => χ x*jet j x) h)

theorem positiveCalendarVarianceExtension_pos (N : ℕ) (χ : ℝ → ℝ)
    (jet : ℕ → ℝ → ℝ) (h x : ℝ) :
    0 < positiveCalendarVarianceExtension N χ jet h x :=
  Real.exp_pos _

theorem positiveCalendarVarianceExtension_eq_one (N : ℕ) {χ : ℝ → ℝ}
    (jet : ℕ → ℝ → ℝ) (h : ℝ) {x : ℝ} (hχ : χ x = 0) :
    positiveCalendarVarianceExtension N χ jet h x = 1 := by
  simp [positiveCalendarVarianceExtension,calendarTaylorPolynomial,hχ]

/-- Where the cutoff is one, the logarithm realizes exactly the
given time derivatives through degree N. -/
theorem iteratedDeriv_log_positiveCalendarVarianceExtension
    (N : ℕ) (χ : ℝ → ℝ) (jet : ℕ → ℝ → ℝ) (x : ℝ) {k : ℕ} (hk : k ≤ N) :
    iteratedDeriv k (fun h => Real.log (positiveCalendarVarianceExtension N χ jet h x)) 0 =
      χ x*jet k x := by
  simp only [positiveCalendarVarianceExtension,Real.log_exp]
  exact iteratedDeriv_calendarTaylorPolynomial_zero N _ hk

/-- The time-strike profile has the common spatial regularity of the
cutoff and the finitely many jet coefficients. -/
theorem contDiff_positiveCalendarVarianceExtension
    (N : ℕ) {χ : ℝ → ℝ} {jet : ℕ → ℝ → ℝ} {m : WithTop ℕ∞}
    (hχ : ContDiff ℝ m χ) (hJet : ∀ j ≤ N, ContDiff ℝ m (jet j)) :
    ContDiff ℝ m (Function.uncurry (positiveCalendarVarianceExtension N χ jet)) := by
  let F := fun (j : ℕ) (p : ℝ × ℝ) =>
    ((χ p.2*jet j p.2)/(j.factorial : ℝ))*p.1^j
  have hF (j : ℕ) (hj : j ∈ range (N+1)) : ContDiff ℝ m (F j) := by
    have h : ContDiff ℝ m (fun p : ℝ × ℝ => χ p.2*jet j p.2) :=
      (hχ.mul (hJet j (Nat.lt_succ_iff.mp (mem_range.mp hj)))).comp contDiff_snd
    exact (h.div_const (j.factorial : ℝ)).mul (contDiff_fst.pow j)
  simpa only [Function.uncurry_def, F, positiveCalendarVarianceExtension,
    calendarTaylorPolynomial, Finset.sum_apply] using (ContDiff.sum hF).exp

/-- The positive extension has a positive lower bound and a finite
upper bound on each compact time-strike band. -/
theorem positiveCalendarVarianceExtension_bounds (N : ℕ) {χ : ℝ → ℝ} {jet : ℕ → ℝ → ℝ}
    (hχ : Continuous χ) (hJet : ∀ j ≤ N, Continuous (jet j))
    {s : Set (ℝ × ℝ)} (hs : IsCompact s) :
    ∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧
      ∀ p ∈ s, positiveCalendarVarianceExtension N χ jet p.1 p.2 ∈ Icc lower upper := by
  let F := Function.uncurry (positiveCalendarVarianceExtension N χ jet)
  have hF : Continuous F :=
    (contDiff_positiveCalendarVarianceExtension N (contDiff_zero.mpr hχ)
      (fun j hj => contDiff_zero.mpr (hJet j hj))).continuous
  by_cases hn : s.Nonempty
  · obtain ⟨x,hx,hMin⟩ := hs.exists_isMinOn hn hF.continuousOn
    obtain ⟨y,hy,hMax⟩ := hs.exists_isMaxOn hn hF.continuousOn
    exact ⟨F x,F y,positiveCalendarVarianceExtension_pos N χ jet x.1 x.2,
      hMax hx,fun p hp => ⟨hMin hp,hMax hp⟩⟩
  · exact ⟨1,1,zero_lt_one,le_rfl,fun p hp => (hn ⟨p,hp⟩).elim⟩

theorem factorialJet_formalDerivative (F : PowerSeries ℝ) (n : ℕ) :
    factorialJet (PowerSeries.derivative F) n = factorialJet F (n+1) := by
  simp only [factorialJet,PowerSeries.coeff_derivative,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ]
  ring

/-- The logarithmic jet has the logarithm of the positive constant as
its first entry. Its remaining entries are the factorial coefficients
of the formal logarithmic derivative. -/
noncomputable def calendarLogDerivativeJet (V : PowerSeries ℝ) : ℕ → ℝ
  | 0 => Real.log (PowerSeries.constantCoeff V)
  | j+1 => factorialJet (PowerSeries.derivative V * V⁻¹) j

theorem factorialJet_calendarLogDerivative_recursion (V : PowerSeries ℝ)
    (hV : PowerSeries.constantCoeff V ≠ 0) (n : ℕ) :
    factorialJet V (n+1) = ∑ j ∈ range (n+1),
      (n.choose j : ℝ)*factorialJet V j*calendarLogDerivativeJet V (n-j+1) := by
  have hProd : V*(PowerSeries.derivative V*V⁻¹) = PowerSeries.derivative V := by
    rw [mul_comm V, mul_assoc, PowerSeries.inv_mul_cancel V hV, mul_one]
  rw [← factorialJet_formalDerivative, ← hProd, factorialJet_mul]
  rfl

/-- Exponentiating the time polynomial of logarithmic coefficients
recovers the prescribed factorial variance jet through degree N. -/
theorem iteratedDeriv_exp_calendarLogDerivativeJet (V : PowerSeries ℝ)
    (hV : 0 < PowerSeries.constantCoeff V) (N : ℕ) {k : ℕ} (hk : k ≤ N) :
    iteratedDeriv k (fun h => Real.exp (calendarTaylorPolynomial N (calendarLogDerivativeJet V) h))
      0 = factorialJet V k := by
  let p := calendarTaylorPolynomial N (calendarLogDerivativeJet V)
  let E := fun h => Real.exp (p h)
  have hP : ContDiff ℝ ∞ p := contDiff_calendarTaylorPolynomial N _
  have hE : ContDiff ℝ ∞ E := hP.exp
  have hED : deriv E = fun t => E t * deriv p t := by
    funext t
    have h := (hP.differentiable (by simp) t).hasDerivAt.exp
    exact h.deriv
  have hPJ (j : ℕ) (hj : j ≤ N) : iteratedDeriv j p 0 = calendarLogDerivativeJet V j :=
    iteratedDeriv_calendarTaylorPolynomial_zero N _ hj
  change iteratedDeriv k E 0 = factorialJet V k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero =>
          have hp₀ : p 0 = Real.log (PowerSeries.constantCoeff V) := by
            simpa only [iteratedDeriv_zero,calendarLogDerivativeJet] using hPJ 0 (Nat.zero_le N)
          simp only [iteratedDeriv_zero, E, hp₀, Real.exp_log hV, factorialJet_zero]
      | succ k =>
          have hD : ContDiff ℝ (k+1) p := hP.of_le (by simp)
          have hD₀ : ContDiffAt ℝ k (deriv p) 0 := hD.deriv'.contDiffAt
          have hE₀ : ContDiffAt ℝ k E 0 := (hE.of_le (by simp)).contDiffAt
          rw [iteratedDeriv_succ', hED, iteratedDeriv_fun_mul hE₀ hD₀,
            factorialJet_calendarLogDerivative_recursion V hV.ne' k]
          apply sum_congr rfl
          intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
          rw [ih j (by omega) (by omega), ← iteratedDeriv_succ', hPJ (k-j+1) (by omega)]

/-- At a log-strike where the cutoff equals one, the positive
extension attains the prescribed variance derivatives. -/
theorem iteratedDeriv_positiveCalendarVarianceExtension_of_logJet
    (N : ℕ) {χ : ℝ → ℝ} (V : ℝ → PowerSeries ℝ) {x : ℝ} (hχ : χ x = 1)
    (hV : 0 < PowerSeries.constantCoeff (V x)) {k : ℕ} (hk : k ≤ N) :
    iteratedDeriv k (fun h =>
      positiveCalendarVarianceExtension N χ (fun j y => calendarLogDerivativeJet (V y) j) h x)
      0 = factorialJet (V x) k := by
  simpa only [positiveCalendarVarianceExtension,hχ,one_mul] using
    iteratedDeriv_exp_calendarLogDerivativeJet (V x) hV N hk

/-- A smooth positive leverage whose square has the prescribed jets
inherits the unique formal positive square root through the same degree. -/
theorem iteratedDeriv_calendarLeverage_of_square
    {V S : PowerSeries ℝ} (hS : 0 < PowerSeries.constantCoeff S) (hSq : S^2 = V)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hF₀ : 0 < F 0) {N : ℕ}
    (hVJet : ∀ k ≤ N, iteratedDeriv k (fun t => (F t)^2) 0 = factorialJet V k)
    {k : ℕ} (hk : k ≤ N) :
    iteratedDeriv k F 0 = factorialJet S k := by
  have hBase : F 0 = PowerSeries.constantCoeff S := by
    have he := hVJet 0 (Nat.zero_le N)
    rw [iteratedDeriv_zero, factorialJet_zero, ← hSq, map_pow] at he
    have hFact : (F 0-PowerSeries.constantCoeff S)*(F 0+PowerSeries.constantCoeff S) = 0 := by
      calc
        _ = (F 0)^2 - (PowerSeries.constantCoeff S)^2 := by ring
        _ = _ := sub_eq_zero.mpr he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFact).resolve_right (add_pos hF₀ hS).ne')
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero => simpa only [iteratedDeriv_zero, factorialJet_zero] using hBase
      | succ j =>
          have hFC : ContDiffAt ℝ (j+1) F 0 := (hF.of_le (by simp)).contDiffAt
          have he := hVJet (j+1) hk
          rw [show (fun t => (F t)^2) = (fun t => F t*F t) from funext (fun t => pow_two (F t)),
            iteratedDeriv_fun_mul hFC hFC, Finset.sum_range_succ, Finset.sum_range_succ'] at he
          simp only [Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,one_mul,
            Nat.sub_self,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,iteratedDeriv_zero,hBase] at he
          have hSum :
              (∑ k ∈ range j, ((j+1).choose (k+1) : ℝ)*iteratedDeriv (k+1) F 0*iteratedDeriv (j-k) F 0) =
                ∑ k ∈ range j, ((j+1).choose (k+1) : ℝ)*factorialJet S (k+1)*factorialJet S (j-k) := by
            apply sum_congr rfl
            intro k hkm
            have hkj := mem_range.mp hkm
            rw [ih (k+1) (by omega) (by omega), ih (j-k) (by omega) (by omega)]
          have hSub (k : ℕ) : j + 1 - (k + 1) = j - k := by omega
          simp only [hSub] at he
          rw [hSum] at he
          rw [factorialJet_calendarLeverage_recursion V S hS hSq j,
            Fin.sum_univ_eq_sum_range (fun k =>
              ((j+1).choose (k+1) : ℝ)*factorialJet S (k+1)*factorialJet S (j-k)) j]
          apply (eq_div_iff (show 2*PowerSeries.constantCoeff S ≠ 0 by positivity)).mpr
          linarith only [he,show iteratedDeriv (j+1) F 0*(2*PowerSeries.constantCoeff S) =
            PowerSeries.constantCoeff S*iteratedDeriv (j+1) F 0 +
              iteratedDeriv (j+1) F 0*PowerSeries.constantCoeff S by ring]

/-- The physical leverage extends positively with the same support
cutoff as the squared leverage, by taking half the logarithmic jet. -/
noncomputable def positiveCalendarLeverageExtension (N : ℕ) (χ : ℝ → ℝ)
    (jet : ℕ → ℝ → ℝ) (h x : ℝ) : ℝ :=
  Real.exp (calendarTaylorPolynomial N (fun j => χ x*jet j x) h / 2)

theorem positiveCalendarLeverageExtension_sq (N : ℕ) (χ : ℝ → ℝ)
    (jet : ℕ → ℝ → ℝ) (h x : ℝ) :
    (positiveCalendarLeverageExtension N χ jet h x)^2 = positiveCalendarVarianceExtension N χ jet h x := by
  rw [positiveCalendarLeverageExtension,positiveCalendarVarianceExtension,pow_two,← Real.exp_add]
  congr 1
  ring

/-- On the unit region of the cutoff, the smooth physical profile
has precisely the calendar derivatives of the positive formal leverage. -/
theorem iteratedDeriv_positiveCalendarLeverageExtension_of_logJet
    (N : ℕ) {χ : ℝ → ℝ} (V : ℝ → PowerSeries ℝ) {x : ℝ} (hχ : χ x = 1)
    (hV : 0 < PowerSeries.constantCoeff (V x)) {S : PowerSeries ℝ}
    (hS : 0 < PowerSeries.constantCoeff S) (hSq : S^2 = V x) {k : ℕ} (hk : k ≤ N) :
    iteratedDeriv k (fun h =>
      positiveCalendarLeverageExtension N χ (fun j y => calendarLogDerivativeJet (V y) j) h x)
      0 = factorialJet S k := by
  refine iteratedDeriv_calendarLeverage_of_square
    (F := fun h => positiveCalendarLeverageExtension N χ (fun j y => calendarLogDerivativeJet (V y) j) h x)
    hS hSq ?_ (Real.exp_pos _) ?_ hk
  · exact ((contDiff_calendarTaylorPolynomial N _).div_const 2).exp
  · intro j hj
    simp only [positiveCalendarLeverageExtension_sq]
    exact iteratedDeriv_positiveCalendarVarianceExtension_of_logJet N V hχ hV hj

end DufetelleMath.Analysis
