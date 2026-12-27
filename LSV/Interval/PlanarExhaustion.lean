/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ProductAction
import Foundations.Analysis.PlanarMollifier

/-!
# Compact planar approximations of the constant function

The same bounded smooth function is dilated. Its derivatives of
positive order converge uniformly to zero. No moment in the price
variable is used to remove this cutoff.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

def ColumnLimit (G : ℕ → smoothCompactTests) (a : ℝ) : Prop :=
  ∃ M : ℝ, ∀ z : ℝ × ℝ, (∀ n, ‖G n z‖ ≤ M) ∧ Tendsto (fun n => G n z) atTop (𝓝 a)

namespace Exhaustion

def c (n : ℕ) := 1/((n:ℝ)+1)
theorem c_pos (n : ℕ) : 0 < c n := by unfold c; positivity
theorem c_limit : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def dilate (f : smoothCompactTests) (k n : ℕ) : smoothCompactTests := by
  have hc : ContDiff ℝ ∞ (fun z : ℝ × ℝ => c n • z) := by fun_prop
  refine ⟨fun z => c n ^ k * f (c n • z),contDiff_const.mul
    (f.property.1.comp hc),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    (IsCompact.image f.property.2 (show Continuous (fun z : ℝ × ℝ => (c n)⁻¹ • z) by fun_prop))
  intro z hz
  have hh : f (c n • z) ≠ 0 := fun he => hz (by simp only [he,mul_zero])
  exact ⟨_,subset_tsupport _ hh,inv_smul_smul₀ (c_pos n).ne' _⟩

def partialTest (f : smoothCompactTests) (v : ℝ × ℝ) : smoothCompactTests :=
  ⟨smoothTestDerivative v f,(f.property.1.fderiv_right (by simp)).clm_apply contDiff_const,
    f.property.2.fderiv_apply ℝ v⟩

theorem derivative (f : smoothCompactTests) (k n : ℕ) (v : ℝ × ℝ) :
    partialTest (dilate f k n) v = dilate (partialTest f v) (k+1) n := by
  apply Subtype.ext
  funext z
  have h := (((f.property.1.differentiable (by simp) (c n • z)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (c n))).const_smul (c n ^ k)).fderiv
  change fderiv ℝ (c n ^ k • ((f : ℝ × ℝ → ℝ) ∘ HSMul.hSMul (c n))) z v = c n ^ (k+1) * fderiv ℝ (f : ℝ × ℝ → ℝ) (c n • z) v
  rw [h]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,pow_succ,mul_assoc]

theorem column (f : smoothCompactTests) (k : ℕ) :
    ColumnLimit (dilate f k) ((0:ℝ)^k * f 0) := by
  obtain ⟨M,hM⟩ := f.property.2.exists_bound_of_continuous f.property.1.continuous
  refine ⟨M,fun z => ⟨fun n => ?_,?_⟩⟩
  · have hc : c n ≤ 1 := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
    change ‖c n ^ k * f (c n • z)‖ ≤ M
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (c_pos n).le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (c_pos n).le hc)).trans (hM _)
  have hz : Tendsto (fun n => c n • z) atTop (𝓝 (0 : ℝ × ℝ)) := by
    simpa only [zero_smul] using c_limit.smul_const z
  exact (c_limit.pow k).mul ((f.property.1.continuous.tendsto 0).comp hz)

theorem exists_columns :
    ∃ G : ℕ → smoothCompactTests, ColumnLimit G 1 ∧
      ColumnLimit (fun n => testDx (G n)) 0 ∧ ColumnLimit (fun n => testDy (G n)) 0 ∧
      ColumnLimit (fun n => testDx (testDx (G n))) 0 ∧
      ColumnLimit (fun n => testDy (testDx (G n))) 0 ∧
      ColumnLimit (fun n => testDy (testDy (G n))) 0 := by
  let b := lsvMollifierBump 0
  let f : smoothCompactTests := ⟨b,b.contDiff,b.hasCompactSupport⟩
  have he : f 0 = 1 := b.eventuallyEq_one.eq_of_nhds
  have h₁ (v : ℝ × ℝ) : ColumnLimit (fun n => partialTest (dilate f 0 n) v) 0 := by
    simp only [derivative]
    simpa using column (partialTest f v) 1
  have h₂ (v w : ℝ × ℝ) :
      ColumnLimit (fun n => partialTest (partialTest (dilate f 0 n) v) w) 0 := by
    simp only [derivative]
    simpa using column (partialTest (partialTest f v) w) 2
  exact ⟨dilate f 0,by simpa only [pow_zero,one_mul,he] using column f 0,
    h₁ (1,0),h₁ (0,1),h₂ (1,0) (1,0),h₂ (1,0) (0,1),h₂ (0,1) (0,1)⟩

end Exhaustion
end
end LSV.Interval
