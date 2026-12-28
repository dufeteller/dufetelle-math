/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ProjectiveComplexification
import Foundations.Analysis.BanachBinomial

open Metric
open scoped Ring

namespace DufetelleMath.Analysis.Complexification

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The projective real embedding preserves a convergent real-exponent binomial sum. -/
theorem ofReal_banachBinomialSeries_sum (a : ℝ) (ha : |a| ≤ 1) (x : A) (hx : ‖x‖ < 1) :
    ofReal ((banachBinomialSeries ℝ A a).sum x) =
      (banachBinomialSeries ℂ (Complexification A) a).sum (ofReal x) := by
  let p := banachBinomialSeries ℝ A a
  let c (n : ℕ) := Ring.choose a n
  have ex : x ∈ eball (0 : A) 1 := by
    rw [← ENNReal.ofReal_one, eball_ofReal]
    exact mem_ball_zero_iff.mpr hx
  have eh := (binomialSeries_hasFPowerSeriesOnBall_of_abs_le_one ℝ A a ha).hasSum ex
  have eh' : HasSum (fun n => c n • x^n) (p.sum x) := by
    have ep (n : ℕ) : p n (fun _ => x) = c n • x^n := by
      change FormalMultilinearSeries.ofScalars A (fun n => algebraMap ℝ ℝ (c n)) n (fun _ => x) = _
      rw [FormalMultilinearSeries.ofScalars_apply_eq, Algebra.algebraMap_self_apply]
    change HasSum (fun n => p n (fun _ => x)) (p.sum (0 + x)) at eh
    simpa only [zero_add, ep] using eh
  have em := eh'.map ofReal.toContinuousLinearMap ofReal.continuous
  have hmap (n : ℕ) : ofReal (c n • x^n) = (algebraMap ℝ ℂ (c n)) • (ofReal x)^n := by
    rw [map_smul, ← ofRealAlgHom_apply, map_pow, ofRealAlgHom_apply]
    exact (algebraMap_smul ℂ (c n) ((ofReal x)^n)).symm
  have cm : HasSum (fun n => (algebraMap ℝ ℂ (c n)) • (ofReal x)^n) (ofReal (p.sum x)) := by
    change HasSum (fun n => ofReal (c n • x^n)) (ofReal (p.sum x)) at em
    simpa only [hmap] using em
  exact cm.tsum_eq.symm.trans (FormalMultilinearSeries.ofScalars_sum_eq _ _).symm

omit [CompleteSpace A] in
/-- The algebra embedding preserves inverses of invertible elements. -/
theorem ofReal_inverse_of_isUnit (x : A) (hx : IsUnit x) :
    ofReal (x⁻¹ʳ) = (ofReal x)⁻¹ʳ := by
  rw [← ofRealAlgHom_apply, ← ofRealAlgHom_apply]
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  let U := Units.map ofRealAlgHom.toMonoidHom u
  change ((U⁻¹ : (Complexification A)ˣ) : Complexification A) = (U : Complexification A)⁻¹ʳ
  exact (Ring.inverse_unit U).symm

end DufetelleMath.Analysis.Complexification
