/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.PrescribedSignedHistory

/-! Signed mark products at prescribed marginals with a nonconstant initial density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
  {μ : Measure E} {ν : ι → Measure E} {Q : ι → Measure E} {P : Measure (ι → E)}
  {F : ι → ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {K : ι → ι → Kernel E E}

open DufetelleMath.Analysis

local notation "H" => (Lp ℝ 2 μ)
local notation "Op" => (H →L[ℝ] H)

/-- A finite product of essentially bounded signed Borel observations gives the
terminal integral of the marked density. The marks may be modified on pivot
null sets. Marks at the initial date or at repeated dates are included. -/
theorem IsL2KernelFlow.prescribed_marked_expectation [IsProbabilityMeasure P] {a : ι} {D : Type*}
    (hk : IsL2KernelFlow Q F K) (hc : IsConsistentTransitionFamily ν K)
    (hν : ∀ t, ν t ≪ Q t)
    (hl : HasTransitionLaw ν K P) (hac : ∀ t, Q t ≪ μ)
    (hi : ∀ t, ∀ v : H, Integrable (fun z => v z) (Q t))
    (hp : ∀ s t, s ≤ t → ∀ v : H, (∀ᵐ z ∂μ, 0 ≤ v z) → ∀ᵐ z ∂μ, 0 ≤ F s t v z)
    (e : H) (he : RepresentsSignedHistory P Q a (fun _ => 1) e) (y : D)
    {n : ℕ} (d : Fin (n+1) → ι) (hd : Monotone d) (hd₀ : d 0 = a)
    (Z : Fin n → D → Op) (M : Fin n → Op)
    (hZ : ∀ i, Z i y = F (d i.castSucc) (d i.succ))
    (m : Fin n → E → ℝ) (hm : ∀ i, Measurable (m i))
    {N : Fin n → ℝ} (hb : ∀ i, ∀ᵐ z ∂μ, ‖m i z‖ ≤ N i)
    (hM : ∀ i, ∀ v : H, ∀ᵐ z ∂μ, M i v z = m i z * v z) :
    let steps := List.ofFn fun i => (Z i,M i)
    (∫ z, markedLinearPropagation steps y e z ∂Q (d (Fin.last n))) =
      ∫ ω, ∏ i : Fin n, m i (ω (d i.succ)) ∂P := by
  let A (i : Fin n) := {z | ‖m i z‖ ≤ N i}
  have hA (i : Fin n) : MeasurableSet (A i) := measurableSet_le (hm i).norm measurable_const
  let g (i : Fin n) := (A i).indicator (m i)
  have hg (i : Fin n) : Measurable (g i) := (hm i).indicator (hA i)
  have heq (i : Fin n) : g i =ᵐ[μ] m i := (hb i).mono fun z hz =>
    indicator_of_mem (show z ∈ A i from hz) (m i)
  have hgB (i : Fin n) (z : E) : ‖g i z‖ ≤ |N i| := by
    by_cases hz : z ∈ A i
    · rw [show g i z = m i z from indicator_of_mem hz _]
      exact le_trans hz (le_abs_self _)
    rw [show g i z = 0 from indicator_of_notMem hz _,norm_zero]
    exact abs_nonneg _
  have hM' (i : Fin n) (v : H) : ∀ᵐ z ∂μ, M i v z = g i z * v z := by
    filter_upwards [hM i v,heq i] with z hz hz'
    rw [hz,hz']
  have h := (hk.prescribed_marked_history hc hl hac hi hp e he y d hd hd₀ Z M hZ g hg hgB hM').2
  have h' := h (fun _ => 1) measurable_const 1 (fun _ => le_of_eq norm_one)
  simp only [mul_one] at h'
  refine h'.symm.trans (integral_congr_ae ?_)
  have hpath (i : Fin n) : ∀ᵐ ω ∂P, g i (ω (d i.succ)) = m i (ω (d i.succ)) := by
    let t := d i.succ
    have hc : P.map (fun ω => ω t) ≪ μ := by
      rw [hl.marginal]
      exact (hν t).trans (hac t)
    exact ae_of_ae_map (measurable_pi_apply t).aemeasurable (hc.ae_eq (heq i))
  exact (ae_all_iff.mpr hpath).mono fun ω hω => Finset.prod_congr rfl fun i _ => hω i

end DufetelleMath.MeasureTheory
