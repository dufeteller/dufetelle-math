/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TensorAction

/-!
# Integrable coefficients of the product rule and convergence of the columns
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open LSV.Interval (Point Cylinder Model testDx testDy testDx_spec testDy_spec)
open SmoothCut (θ C)
namespace Tensor
variable {D : Market} {P : Parameters} {n : ℕ} {u v : ℝ → ℝ} {ν y : ℝ}

open LSV.Interval (Balance DominatedLimit ColumnLimit)
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → smoothCompactTests}
  {F : Sequence D P μ φ} (L : F.Limit)


def Regular (u : ℝ → ℝ) := ContDiff ℝ ∞ u ∧ HasCompactSupport u

theorem Regular.slope (h : Regular u) : Regular (deriv u) :=
  ⟨h.1.deriv',h.2.deriv⟩

theorem Regular.bound (h : Regular u) : ∃ K : ℝ, ∀ x, ‖u x‖ ≤ K :=
  h.2.exists_bound_of_continuous h.1.continuous

theorem tensor_bound (hu : Regular u) (hv : Bounded v) :
    ∃ B, ∀ᵐ w ∂(D.model P).occupation L.p, ‖u w.2.1*v w.2.2‖ ≤ B := by
  obtain ⟨A,hA⟩ := hu.bound
  obtain ⟨B,hB⟩ := hv
  refine ⟨A*B,?_⟩
  filter_upwards [(D.model P).occupation_domain L.p] with w hw
  rw [norm_mul]
  exact mul_le_mul (hA _) (hB _ hw.2) (norm_nonneg _) ((norm_nonneg _).trans (hA w.2.1))

theorem tensor_int {f : Point → ℝ} (hf : Integrable f ((D.model P).occupation L.p))
    (hu : Regular u) (hv : Bounded v) (hm : Measurable v) :
    Integrable (fun w => u w.2.1*v w.2.2*f w) ((D.model P).occupation L.p) := by
  obtain ⟨B,hB⟩ := tensor_bound L hu hv
  exact hf.bdd_mul (((hu.1.continuous.measurable.comp measurable_snd.fst).mul
    (hm.comp measurable_snd.snd)).aestronglyMeasurable) hB

theorem coefficients (hu : Regular u) (hv : ContDiff ℝ ∞ v) (hb : Bounded v)
    (hb' : Bounded (deriv v)) (hb'' : Bounded (deriv (deriv v))) :
    Integrable (generator D P L.p u v) ((D.model P).occupation L.p) ∧
    Integrable (horizontal D P L.p u v) ((D.model P).occupation L.p) ∧
    Integrable (vertical D P L.p u v) ((D.model P).occupation L.p) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := L.characteristics
  have hm := hv.continuous.measurable
  have hm' := measurable_deriv v
  exact ⟨(((tensor_int L h₂ hu hb' hm').fun_add
    (tensor_int L (h₃.div_const 2) hu hb'' (measurable_deriv _))).fun_add
      ((tensor_int L (h₁.div_const 2) hu.slope.slope hb hm).fun_add
        (tensor_int L (h₁.div_const 2).neg hu.slope hb hm))).fun_add
          (tensor_int L h₄ hu.slope hb' hm'),
    (tensor_int L h₁ hu.slope hb hm).fun_add (tensor_int L h₄ hu hb' hm'),
    (tensor_int L h₃ hu hb' hm').fun_add (tensor_int L h₄ hu.slope hb hm)⟩

theorem columns (hu : Regular u) (hv : ContDiff ℝ ∞ v) (hb : Bounded v)
    (hb' : Bounded (deriv v)) (hb'' : Bounded (deriv (deriv v)))
    {G : ℕ → smoothCompactTests}
    (hg : ColumnLimit G 1) (hx : ColumnLimit (fun n => testDx (G n)) 0)
    (hy : ColumnLimit (fun n => testDy (G n)) 0)
    (hxx : ColumnLimit (fun n => testDx (testDx (G n))) 0)
    (hxy : ColumnLimit (fun n => testDy (testDx (G n))) 0)
    (hyy : ColumnLimit (fun n => testDy (testDy (G n))) 0) :
    DominatedLimit ((D.model P).occupation L.p)
      (fun n w => Physical.action D P L.p (probe hu.1 hv (G n)) w)
      (generator D P L.p u v) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := L.characteristics
  obtain ⟨hi,hj,hk⟩ := coefficients L hu hv hb hb' hb''
  obtain ⟨B,hB⟩ := tensor_bound L hu hb
  have ha := ((((hy.product h₂).add (hyy.product (h₃.div_const 2))).add
    ((hxx.product (h₁.div_const 2)).add (hx.product (h₁.div_const 2).neg))).add
    (hxy.product h₄)).weight hB
  have he := ((ha.add (hg.product hi)).add (hx.product hj)).add (hy.product hk)
  simp only [mul_zero,mul_one,zero_add,add_zero] at he
  simp_rw [action]
  exact he

end Tensor

end
end LSV.Calibration.CIR
