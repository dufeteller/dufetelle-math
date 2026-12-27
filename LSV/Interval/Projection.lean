/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.GalerkinFamily
import LSV.Interval.MomentInverse

/-!
# Projection onto corrected moments

The supporting inequalities for the two fibres give monotonicity of the
actual moment map after integration against the fixed price marginal.
There is no covariance invertibility hypothesis, even at rank one.
-/

open MeasureTheory Set Real
open scoped BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

namespace Family

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]
variable (A : Family P ι) (Q : ProbabilityMeasure ℝ)

theorem z_average (θ ψ : ι → ℝ) (x : ℝ) :
    (∫ y, (A.fibre ψ x).z y ∂(A.fibre θ x).law) =
      (∑ i, ψ i * A.conditional θ x i) / A.scale := by
  have hi (i : ι) : Integrable (fun y => A.test i (x,y)) (A.fibre θ x).law :=
    Integrable.of_bound ((A.test i).continuous.measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
        (ae_of_all _ fun y => (A.test i).norm_coe_le_norm (x,y))
  change (∫ y, (∑ i, ψ i * A.test i (x,y)) / A.scale ∂(A.fibre θ x).law) = _
  rw [integral_div,integral_finsetSum _ (fun i _ => (hi i).const_mul (ψ i))]
  simp only [integral_const_mul,conditional]

/-- A secant of the scaled log-partition is bounded below by the
linear functional associated with the starting density. -/
theorem conditional_support (θ ψ : ι → ℝ) (x : ℝ) :
    (∑ i, (ψ i - θ i) * A.conditional θ x i) ≤
      A.scale * (log (A.fibre ψ x).Z - log (A.fibre θ x).Z) := by
  have h := (A.fibre ψ x).supporting (A.fibre θ x) rfl rfl
  rw [A.z_average, A.z_average, ← sub_div, div_le_iff₀ A.scale_pos,mul_comm _ A.scale] at h
  simpa only [sub_mul, Finset.sum_sub_distrib] using h

theorem conditional_monotone (θ ψ : ι → ℝ) (x : ℝ) :
    0 ≤ ∑ i, (θ i - ψ i) * (A.conditional θ x i - A.conditional ψ x i) := by
  have h1 := A.conditional_support θ ψ x
  have h2 := A.conditional_support ψ θ x
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib] at h1 h2 ⊢
  linarith

theorem raw_monotone : MomentMonotone (A.raw Q) := by
  intro θ ψ
  let G (i : ι) (x : ℝ) := (θ i - ψ i) * (A.conditional θ x i - A.conditional ψ x i)
  have hi (i : ι) : Integrable (G i) (Q : Measure ℝ) :=
    ((A.conditional_integrable Q θ i).sub (A.conditional_integrable Q ψ i)).const_mul _
  have hn : 0 ≤ ∫ x, ∑ i, G i x ∂(Q : Measure ℝ) :=
    integral_nonneg (A.conditional_monotone θ ψ)
  rw [integral_finsetSum _ (fun i _ => hi i)] at hn
  refine hn.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  unfold G raw
  rw [integral_const_mul,integral_sub (A.conditional_integrable Q θ i)
    (A.conditional_integrable Q ψ i)]

theorem corrected_bijective {ε : ℝ} (hε : 0 < ε) :
    Function.Bijective (corrected (A.raw Q) ε) := by
  refine ⟨(A.raw_monotone Q).injective hε,?_⟩
  apply corrected_surjective (A.continuous_raw Q) (fun i => ‖A.test i‖) _ hε
  intro θ i
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact A.raw_bound Q θ i

/-- The selected parameter is defined for every prescribed moment vector,
including vectors outside the range of the uncorrected moment map. -/
def project (ε : ℝ) (m : ι → ℝ) := Function.invFun (corrected (A.raw Q) ε) m

theorem project_spec {ε : ℝ} (hε : 0 < ε) (m : ι → ℝ) :
    corrected (A.raw Q) ε (A.project Q ε m) = m :=
  Function.rightInverse_invFun (A.corrected_bijective Q hε).2 m

theorem project_unique {ε : ℝ} (hε : 0 < ε) (m θ : ι → ℝ)
    (he : corrected (A.raw Q) ε θ = m) : θ = A.project Q ε m :=
  (A.corrected_bijective Q hε).1 (he.trans (A.project_spec Q hε m).symm)

theorem project_bound {ε : ℝ} (hε : 0 < ε) (m n : ι → ℝ) :
    ε^2 * (∑ i, (A.project Q ε m i - A.project Q ε n i)^2) ≤ ∑ i, (m i - n i)^2 := by
  have h := (A.raw_monotone Q).inverse_estimate hε (A.project Q ε m) (A.project Q ε n)
  rwa [A.project_spec Q hε m, A.project_spec Q hε n] at h

theorem project_lipschitz {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ⟨Real.sqrt (Fintype.card ι : ℝ) / ε,by positivity⟩ (A.project Q ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro m n
  have h := (A.raw_monotone Q).inverse_bound hε (A.project Q ε m) (A.project Q ε n)
  rw [A.project_spec Q hε m, A.project_spec Q hε n] at h
  rw [dist_eq_norm,dist_eq_norm]
  exact h

end Family
end
end LSV.Interval
