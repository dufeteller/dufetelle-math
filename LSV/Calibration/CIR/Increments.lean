/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Tail

/-!
# Uniform Lipschitz bounds for the corrected moments of every fixed test
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open V5.Tests (value)

def error (n : ℕ) := √(penalty n * F.K)

theorem error_tends : Tendsto F.error atTop (𝓝 0) := by
  unfold error
  simpa only [zero_mul,sqrt_zero] using (V5.penalty_tends.mul_const F.K).sqrt

theorem balance (n : ℕ) (i : Fin (n+1)) {s : ℝ} (hs : s ∈ Icc 0 D.T) :
    |value (φ i.val) (F.law n s) - F.u n s i| ≤ F.error n := by
  rcases hs.1.eq_or_lt with h | h
  · subst s
    rw [F.law_zero,(F.valid n).2.1]
    change |value (φ i.val) μ - value (φ i.val) μ| ≤ _
    rw [sub_self,abs_zero]
    exact sqrt_nonneg _
  let t : D.Time := ⟨s,h,hs.2⟩
  let v := F.dual n t
  have he : value (φ i.val) (F.law n s) + penalty n*v i = F.u n s i := by
    rw [law,dite_eq_left (show s ∈ Ioc 0 D.T from t.property)]
    exact (congrArg (· + penalty n*v i) ((F.A n).joint_moment (F.Z.Q s) (D.temp F.m t) v i)).trans
      (congrFun ((F.J n).corrected (t,F.u n s)) i)
  have hn := penalty_pos n
  have hv := (F.split_bound n t).2.1
  have hsqi : (v i)^2 ≤ ∑ j, (v j)^2 :=
    Finset.single_le_sum (f := fun j => (v j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hj : penalty n * (v i)^2 ≤ F.K := (mul_le_mul_of_nonneg_left hsqi hn.le).trans hv
  have hh : (penalty n * v i)^2 ≤ penalty n*F.K := by
    linarith only [mul_le_mul_of_nonneg_left hj hn.le]
  rw [← he,sub_add_cancel_left,abs_neg]
  exact (sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt hh)

theorem solves (n : ℕ) : (F.J n).Solves (F.u n) D.T := (F.valid n).2.2.1

def velocity (n : ℕ) (i : Fin (n+1)) (s : ℝ) :=
  (F.J n).rate s (F.u n s) i

theorem velocity_integrable (n : ℕ) (i : Fin (n+1)) :
    IntegrableOn (F.velocity n i) (Icc 0 D.T) :=
  (ContinuousLinearMap.proj i : (Fin (n+1) → ℝ) →L[ℝ] ℝ).integrable_comp (F.solves n).1

theorem increment (n : ℕ) (i : Fin (n+1)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    F.u n t i - F.u n s i = ∫ r in Ioc s t, F.velocity n i r := by
  have ha : s ∈ Icc 0 D.T := ⟨hs,hst.trans ht⟩
  have hb : t ∈ Icc 0 D.T := ⟨hs.trans hst,ht⟩
  have hi := (F.solves n).1.mono_set (show Ioc s t ⊆ Icc 0 D.T from
    fun _ hx => ⟨hs.trans hx.1.le,hx.2.trans ht⟩)
  have he := (ContinuousLinearMap.proj i : (Fin (n+1) → ℝ) →L[ℝ] ℝ).integral_comp_comm hi
  rw [← Pi.sub_apply,(F.solves n).2 t hb,(F.solves n).2 s ha,add_sub_add_left_eq_sub,
    Interval.primitive_increment (F.solves n).1 ha hb hst]
  exact he.symm

theorem velocity_bound (n : ℕ) (i : Fin (n+1)) {s : ℝ} (hs : s ∈ Ioc 0 D.T) :
    |F.velocity n i s| ≤ Stage.envelope P D (φ i.val) := by
  let t : D.Time := ⟨s,hs⟩
  have he := norm_integral_le_of_norm_le_const (μ := (F.Z.Q s : Measure ℝ))
    (f := fun x => (F.A n).generator D F.m (φ i.val) (t,F.dual n t,x))
    (ae_of_all _ fun x => (F.A n).generator_bound D F.m (φ i.val) (t,F.dual n t,x))
  simp only [probReal_univ,mul_one] at he
  rw [velocity,Scheme.rate,dite_eq_left (show s ∈ Ioc 0 (F.J n).D.T from hs)]
  exact he

end Sequence

end
end LSV.Calibration.CIR
