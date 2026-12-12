import Foundations.Analysis.IntegratedDissipativeEnergy
import Mathlib.Tactic.Positivity

/-! Explicit bounds for a dissipative energy inequality with source and lower-order terms. -/

open MeasureTheory Set intervalIntegral

namespace DufetelleMath.Analysis

/-- Absorb the mixed terms in the energy inequality with the constant
used in the zero-trace estimate of Appendix A. -/
theorem dissipative_energy_absorb_budget {K g A D F e : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g)
    (h : e / 2 + g * D ^ 2 ≤ K * (A ^ 2 + A * D + (A + D) * F)) :
    e + g * D ^ 2 ≤ 4 * (K + K ^ 2 / g + 1) * (A ^ 2 + F ^ 2) := by
  let k := K ^ 2 / g
  have hk : 0 ≤ k := div_nonneg (sq_nonneg K) hg.le
  have hm : 2 * K * (A + F) * D ≤ g * D ^ 2 + k * (A + F) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hg).mp
    have eₖ : g * k = K ^ 2 := by dsimp only [k]; field_simp
    rw [mul_add g, ← mul_assoc g k, eₖ]
    nlinarith only [sq_nonneg (g * D - K * (A + F))]
  have hf : 2 * K * (A * F) ≤ K * (A ^ 2 + F ^ 2) := by
    nlinarith only [mul_nonneg hK (sq_nonneg (A - F))]
  have hf' : k * (A + F) ^ 2 ≤ 2 * k * (A ^ 2 + F ^ 2) := by
    nlinarith only [mul_nonneg hk (sq_nonneg (A - F))]
  change e + g * D ^ 2 ≤ 4 * (K + k + 1) * (A ^ 2 + F ^ 2)
  nlinarith only [h, hm, hf, hf', mul_nonneg hK (sq_nonneg A),
    mul_nonneg hK (sq_nonneg F), mul_nonneg hk (sq_nonneg A),
    mul_nonneg hk (sq_nonneg F), sq_nonneg A, sq_nonneg F]

/-- At zero trace, explicit uniform and integrated bounds follow from the
weighted energy inequality and the comparison of the weighted energy to
the square of the state norm. -/
theorem dissipative_energy_bounds_of_budget {T K g P : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hg : 0 < g) (hP : 0 < P) (E A D F : ℝ → ℝ)
    (cE : ContinuousOn E (Icc 0 T)) (cD : ContinuousOn D (Icc 0 T)) (cF : ContinuousOn F (Icc 0 T))
    (hzero : E 0 = 0) (hE : ∀ t ∈ Icc 0 T, A t ^ 2 ≤ P * E t)
    (hbal : ∀ t ∈ Ioo 0 T, ∃ e, HasDerivAt E e t ∧
      e / 2 + g * D t ^ 2 ≤ K * (A t ^ 2 + A t * D t + (A t + D t) * F t)) :
    let L := 4 * (K + K ^ 2 / g + 1)
    let S := L * Real.exp (L * P * T)
    (∀ t ∈ Icc 0 T, A t ^ 2 ≤ P * S * (∫ t in (0 : ℝ)..T, F t ^ 2)) ∧
    (∫ t in (0 : ℝ)..T, D t ^ 2) ≤ L * (1 + T * P * S) *
      (∫ t in (0 : ℝ)..T, F t ^ 2) / g := by
  intro L S
  let a := L * P
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have ha : 0 ≤ a := mul_nonneg hL hP.le
  have hET (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ E t := by
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hE t ht)) hP
  have htime := dissipative_energy_le hT E (fun t => D t ^ 2) (fun t => F t ^ 2)
    ha hg.le hL cE (cD.fun_pow 2) (cF.fun_pow 2) (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun t ht => by
      obtain ⟨e,he,hb⟩ := hbal t ht
      refine ⟨e,he,(dissipative_energy_absorb_budget hK hg hb).trans ?_⟩
      change L * (A t ^ 2 + F t ^ 2) ≤ (L * P) * E t + L * F t ^ 2
      rw [mul_add L, mul_assoc L P]
      exact add_le_add (mul_le_mul_of_nonneg_left (hE t (Ioo_subset_Icc_self ht)) hL) le_rfl)
  let N := ∫ t in (0 : ℝ)..T, F t ^ 2
  have nN : 0 ≤ N := integral_nonneg hT fun _ _ => sq_nonneg _
  have hS (t : ℝ) (ht : t ∈ Icc 0 T) :
      E t + g * (∫ r in (0 : ℝ)..t, D r ^ 2) ≤ S * N := by
    have hmono : (∫ r in (0 : ℝ)..t, F r ^ 2) ≤ N := by
      apply integral_mono_interval le_rfl ht.1 ht.2
      · exact ae_of_all _ (fun r => sq_nonneg (F r))
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hT]
        exact cF.fun_pow 2
    have hsource : 0 ≤ L * N := mul_nonneg hL nN
    have he : Real.exp (a * t) ≤ Real.exp (a * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha)
    calc
      E t + g * (∫ r in (0 : ℝ)..t, D r ^ 2)
          ≤ Real.exp (a * t) * (L * ∫ r in (0 : ℝ)..t, F r ^ 2) := by
        simpa only [hzero, sub_zero, zero_add] using htime t ht
      _ ≤ Real.exp (a * t) * (L * N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hL) (Real.exp_nonneg _)
      _ ≤ Real.exp (a * T) * (L * N) := mul_le_mul_of_nonneg_right he hsource
      _ = S * N := by dsimp only [a,S]; ring
  refine ⟨fun t ht => ?_, ?_⟩
  · have hn := mul_nonneg hg.le (integral_nonneg (μ := volume) ht.1 fun r _ => sq_nonneg (D r))
    have hEt : E t ≤ S * N := by linarith only [hS t ht, hn]
    rw [mul_assoc]
    exact (hE t ht).trans (mul_le_mul_of_nonneg_left hEt hP.le)
  · have hG := hS T (right_mem_Icc.mpr hT)
    have htn := hET T (right_mem_Icc.mpr hT)
    have low : (∫ t in (0 : ℝ)..T, D t ^ 2) * g ≤ S * N := by linarith only [hG, htn]
    have expb : Real.exp (a * T) ≤ 1 + a * T * Real.exp (a * T) := by
      have expneg := Real.add_one_le_exp (-(a * T))
      have tmp := mul_le_mul_of_nonneg_right expneg (Real.exp_nonneg (a * T))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at tmp
      linarith only [tmp]
    have hLS : S ≤ L * (1 + T * P * S) := by
      dsimp only [S]
      calc
        L * Real.exp (a * T) ≤ L * (1 + a * T * Real.exp (a * T)) :=
          mul_le_mul_of_nonneg_left expb hL
        _ = L * (1 + T * P * (L * Real.exp (L * P * T))) := by dsimp only [a]; ring
    exact (le_div_iff₀ hg).mpr (low.trans (mul_le_mul_of_nonneg_right hLS nN))

end DufetelleMath.Analysis
