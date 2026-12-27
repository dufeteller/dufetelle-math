/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LoadingProbe

/-!
# Factor balance on the full positive ray for the Heston, 3/2 and 4/2 loadings
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.CIRLoading (data index variance)
open V5.Solution (observe)
open LSV.Interval (Cylinder Model Point Balance DominatedLimit ColumnLimit testDx testDy testDx_spec testDy_spec)
open FactorProbe HestonPreparation
open Sequence.Limit (reaction)
namespace Loading

variable {F : V5.CIRLoading.Inputs} {A : V5.Target (data F)} {U : V5.Potential (data F)}
  {E : V5.Directions (data F)} {B : V5.Bounds U E} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} (S : V5.Solution A B μ Q) {r s t : ℝ}

theorem factor_column (hs : 0 < s) {G : ℕ → smoothCompactTests}
    (hg : ColumnLimit G 1) (hx : ColumnLimit (fun n => testDx (G n)) 0)
    (hy : ColumnLimit (fun n => testDy (G n)) 0)
    (hxx : ColumnLimit (fun n => testDx (testDx (G n))) 0)
    (hxy : ColumnLimit (fun n => testDy (testDx (G n))) 0)
    (hyy : ColumnLimit (fun n => testDy (testDy (G n))) 0) :
    DominatedLimit ((data F).scalarModel.occupation S.p)
      (fun n w => (data F).action S.p (probe s (G n)) w)
      (fun w => reaction (params F) s w.2.2) := by
  obtain ⟨hv,hb,he,hc⟩ := S.characteristics
  have hh : ∀ᵐ w ∂(data F).scalarModel.occupation S.p, ‖value s w.2.2‖ ≤ 1 := by
    filter_upwards [(data F).scalarModel.occupation_domain S.p] with w hw
    have hp : 0 < w.2.2 := hw.2
    rw [value,Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp.le hs.le))
  have hk (a : ℝ) : ∀ᵐ w ∂(data F).scalarModel.occupation S.p, ‖a*value s w.2.2‖ ≤ ‖a‖ :=
    hh.mono fun w h => by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) h
  have h₁ := ((((hy.product hb).add (hyy.product (he.div_const 2))).add
    ((hxx.product (hv.div_const 2)).add (hx.product (hv.div_const 2).neg))).add
    (hxy.product hc)).weight hh
  have h₂ := (((hg.product hb).add (hy.product he)).add (hx.product hc)).weight (hk (-s))
  have h₃ := (hg.product (he.div_const 2)).weight (hk (s^2))
  have h := (h₁.add h₂).add h₃
  simp only [mul_zero,mul_one,zero_add,add_zero] at h
  simp_rw [action]
  exact h

theorem factor_balance (hs : 0 < s) :
    Balance (data F).scalarModel μ S.ν ((data F).scalarModel.occupation S.p)
      (fun w => value s w.2.2) (fun w => reaction (params F) s w.2.2) := by
  obtain ⟨G,hg,hx,hy,hxx,hxy,hyy⟩ := LSV.Interval.Exhaustion.exists_columns
  have hi (η : ProbabilityMeasure (ℝ × ℝ)) (hη : ∀ᵐ z ∂(η : Measure (ℝ × ℝ)), 0 ≤ z.2) :
      DominatedLimit (η : Measure (ℝ × ℝ)) (fun n z => probe s (G n) z)
        (fun z => value s z.2) := by
    have hh : ∀ᵐ z ∂(η : Measure (ℝ × ℝ)), ‖value s z.2‖ ≤ 1 := by
      filter_upwards [hη] with z hz
      rw [value,Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz hs.le))
    simpa only [mul_one,id_eq] using! (hg.base id).weight hh
  have hb (g : smoothCompactTests) : Balance (data F).scalarModel μ S.ν ((data F).scalarModel.occupation S.p)
      (fun w => g w.2) ((data F).action S.p g) := by
    refine ⟨LSV.Interval.compact_lift g measurable_id,
      fun _ _ => LSV.Interval.compact_lift g measurable_id,S.equation.action_integrable g,fun t ht => ?_⟩
    exact sub_eq_iff_eq_add'.mpr (S.equation.balance g t ht)
  have hl (t : ℝ) : ∀ᵐ z ∂(S.ν t : Measure (ℝ × ℝ)), 0 ≤ z.2 :=
    (S.equation.lives t).mono (fun _ hz => le_of_lt hz)
  refine Balance.limit (fun n => hb (probe s (G n))) (hi μ ?_) (fun t _ => hi _ (hl t))
    (factor_column S hs hg hx hy hxx hxy hyy)
  rw [← S.equation.start]
  exact hl _


end Loading


end
end LSV.Calibration.CIR
