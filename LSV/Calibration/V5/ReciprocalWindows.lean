/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalBounded

/-!
# Exhaustion controlling the martingale, its bracket and the inverse state
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV.Calibration.V5
noncomputable section

open ProbabilityTheory
namespace CIRLoading
namespace Mesh

variable {T : ℝ} {s t : Icc (0:ℝ) T}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
  {M N A G : Icc (0:ℝ) T → Ω → ℝ} {q : ℝ → Ω → ℝ} {R : ℝ}

open OriginalLSVCoefficientValues

omit [IsProbabilityMeasure μ] in
theorem windows (hT : 0 ≤ T) (X J C : Ω → C(Icc (0:ℝ) T,ℝ))
    (hx : StronglyAdapted ℱ (fun u w => X w u))
    (hj : StronglyAdapted ℱ (fun u w => J w u))
    (hc : StronglyAdapted ℱ (fun u w => C w u))
    (hp : ∀ᵐ w ∂μ, ∀ u, 0 < X w u) (hC : ∀ w u, 0 ≤ C w u) :
    ∃ χ : ℕ → Ω → Icc (0:ℝ) T,
      (∀ n, IsStoppingTime ℱ (fun w => (χ n w : WithTop (Icc (0:ℝ) T)))) ∧
      (∀ᵐ w ∂μ, ∀ᶠ n in atTop, (χ n w).val = T) ∧
      ∀ n : ℕ, ∀ w, 0 < (χ n w).val → ∀ u ≤ χ n w,
        |J w u| ≤ n+1 ∧ |C w u| ≤ n+1 ∧ (n+1:ℝ)⁻¹ ≤ X w u := by
  let : Fact (0 ≤ T) := ⟨hT⟩
  let R (n : ℕ) := (n:ℝ)+1
  have hr (n) : 0 < R n := by unfold R; positivity
  let Y (n : ℕ) (w : Ω) : C(Icc (0:ℝ) T,ℝ) :=
    ⟨fun u => C w u + (max (2*R n)⁻¹ (X w u))⁻¹,
      (C w).continuous.add ((continuous_const.max (X w).continuous).inv₀ (fun u =>
        (lt_of_lt_of_le (inv_pos.mpr (mul_pos two_pos (hr n))) (le_max_left _ _)).ne'))⟩
  let Z (n : ℕ) w := (J w).prodMk (Y n w)
  have hZ (n) : StronglyAdapted ℱ (fun u w => Z n w u) := fun u =>
    (hj u).prodMk ((hc u).add ((measurable_const.max (hx u).measurable).inv.stronglyMeasurable))
  let χ n w := planarPathExit T hT (R n) (Z n w)
  refine ⟨χ,fun n => planarPathExit_adapted ℱ (Z n) (hZ n) (R n),?_,?_⟩
  · filter_upwards [hp] with w hw
    let V : C(Icc (0:ℝ) T,ℝ) :=
      ⟨fun u => C w u + (X w u)⁻¹,(C w).continuous.add ((X w).continuous.inv₀
        (fun u => (hw u).ne'))⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max ‖J w‖ ‖V‖))] with n hn
    have hu : ‖Z n w‖ ≤ (n:ℝ) := by
      apply (ContinuousMap.norm_le _ (Nat.cast_nonneg _)).mpr
      intro u
      rw [Prod.norm_def]
      apply max_le ((J w).norm_coe_le_norm u |>.trans ((le_max_left _ _).trans hn))
      change |C w u + (max (2*R n)⁻¹ (X w u))⁻¹| ≤ _
      rw [abs_of_nonneg (add_nonneg (hC w u) (inv_nonneg.mpr ((hw u).le.trans (le_max_right _ _))))]
      exact (add_le_add le_rfl (inv_anti₀ (hw u) (le_max_right _ _))).trans
        ((le_abs_self (V u)).trans ((V.norm_coe_le_norm u).trans ((le_max_right _ _).trans hn)))
    have he : χ n w = ⊤ := energyLevelStop_eq_top_of_total_lt
      (fun t z => ‖planarStoppedPath t z‖) planarStoppedPath_norm_monotone (R n) (Z n w)
        ((planarStoppedPath_norm_le _ _).trans_lt (hu.trans_lt (lt_add_one _)))
    rw [he]
    rfl
  intro n w hw u hu
  have hi : ‖Z n w ⟨0,le_rfl,hT⟩‖ < R n := by
    by_contra! h
    have he : χ n w = ⟨0,le_rfl,hT⟩ := planarPathExit_zero_of_initial_ge _ _ _ _ h
    rw [he] at hw
    exact (lt_irrefl _ hw)
  have hb := planarPathExit_stopped_norm_le T hT (R n) (Z n w) hi u
  rw [min_eq_left hu] at hb
  have hs : C w u + (max (2*R n)⁻¹ (X w u))⁻¹ ≤ R n :=
    (le_abs_self _).trans ((norm_snd_le _).trans hb)
  have hm : 0 < max (2*R n)⁻¹ (X w u) :=
    lt_of_lt_of_le (inv_pos.mpr (mul_pos two_pos (hr n))) (le_max_left _ _)
  have hi' : (R n)⁻¹ ≤ max (2*R n)⁻¹ (X w u) :=
    (inv_le_comm₀ (hr n) hm).mpr ((le_add_of_nonneg_left (hC w u)).trans hs)
  refine ⟨(norm_fst_le _).trans hb,?_,?_⟩
  · rw [abs_of_nonneg (hC _ _)]
    exact (le_add_of_nonneg_right (inv_pos.mpr hm).le).trans hs
  exact (le_max_iff.mp hi').resolve_left (not_le.mpr
    (inv_strictAnti₀ (hr n) (by linarith [hr n] : R n < 2*R n)))

end Mesh
end CIRLoading

end
end LSV.Calibration.V5
