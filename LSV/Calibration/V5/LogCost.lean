/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.LogSection
import LSV.Calibration.V5.ScorePowers

/-!
# Both terms of the logarithmic estimate from one relative cost
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


theorem Bounds.log_cost (B : Bounds P D) {w : Point} (hw : w ∈ d.domain)
    {M β : ℝ} (hM : 0 < M) (hβ : 1 < β) :
    let v := d.normalized w
    let a := v / M
    v + v⁻¹ ≤ 2 + B.cost β M w ∧
    0 ≤ a * D.l w^2 / d.gap w ∧ a * D.l w^2 / d.gap w ≤ B.cost β M w := by
  have hp := d.gap_bounds hw
  have hv : 0 < d.normalized w := div_pos (d.V_pos _ hw.1 _ _ hw.2) (d.scale.positive _)
  have ho := hp.1
  have ha := div_pos hv hM
  have hx {u : ℝ} (hu : 0 < u) : u ≤ 1 + u^β := by
    rcases le_total u 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (rpow_nonneg hu.le _))
    exact (Real.self_le_rpow_of_one_le h hβ.le).trans (le_add_of_nonneg_left zero_le_one)
  have hl := mul_nonneg ha.le (sq_nonneg (D.l w))
  have hk := div_nonneg hl ho.le
  have he := div_le_div_of_nonneg_right
    (le_add_of_nonneg_left (add_nonneg (sq_nonneg (D.drift w)) (sq_nonneg (D.mixed w)))) ho.le
      (a := d.normalized w / M * D.l w^2)
  have h₀ := Real.rpow_nonneg (mul_nonneg ho.le ha.le) (-β)
  have h₁ := Real.rpow_nonneg (mul_nonneg ho.le (sq_nonneg (d.eta w))) (-β)
  have h₂ := Real.rpow_nonneg (add_nonneg (abs_nonneg (d.b w)) (sq_nonneg (d.eta w))) B.h
  unfold cost
  dsimp only
  refine ⟨?_,hk,?_⟩
  · linarith only [hx hv,hx (inv_pos.mpr hv),h₀,h₁,h₂,hk,he]
  linarith only [h₀,h₁,h₂,he,rpow_nonneg hv.le β,rpow_nonneg (inv_nonneg.mpr hv.le) β]

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  {B : Bounds P D} {r δ : ℝ}

include hL in
theorem centered_power (H : Target d) (hr : B.Allows r) (hδ : 0 < δ)
    (z : Inputs d ι) (ht : δ ≤ (z.1:ℝ))
    (hi : Integrable (fun y => B.cost (r/(2-r)) (A.mean d.normalized z) (z.1,z.2.2,y))
      (A.law z)) :
    let m := A.law z
    Integrable (fun y => |A.centered φ z y|^r) m ∧
    (∫ y, |A.centered φ z y|^r ∂m) ≤ (δ^r)⁻¹ *
      ((H.amin⁻¹+1)*(z.1:ℝ)^2*A.dissipationMean φ z +
        ∫ y, B.cost (r/(2-r)) (A.mean d.normalized z) (z.1,z.2.2,y) ∂m) := by
  intro m
  have hd : Integrable (A.dissipation φ z) m :=
    d.dissipation_integrable (Ioc_subset_Icc_self z.1.property) (A.supported z)
      (A.squares φ hL B H z).2
  let a := (H.amin⁻¹+1)*(z.1:ℝ)^2
  have hj := ((hd.const_mul a).fun_add hi).const_mul ((δ^r)⁻¹)
  have hp : 0 < δ^r := Real.rpow_pos_of_pos hδ _
  have hb : ∀ᵐ y ∂m, |A.centered φ z y|^r ≤ (δ^r)⁻¹ *
      (a * A.dissipation φ z y + B.cost (r/(2-r)) (A.mean d.normalized z) (z.1,z.2.2,y)) := by
    filter_upwards [A.supported z] with y hy
    rw [le_inv_mul_iff₀ hp]
    refine le_trans ?_ (A.remove_weights φ hL B H hr z hy)
    unfold tiltedPowers
    refine le_trans ?_ (le_add_of_nonneg_right (rpow_nonneg (abs_nonneg _) _))
    rw [abs_mul,abs_of_pos z.1.property.1,Real.mul_rpow z.1.property.1.le (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow hδ.le ht (zero_le_one.trans hr.1.le))
      (rpow_nonneg (abs_nonneg _) _)
  have he := hj.mono_nonneg ((A.grade_centered φ z).measurable.norm.pow_const r).aestronglyMeasurable
    (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _) hb
  refine ⟨he,(integral_mono_ae he hj hb).trans_eq ?_⟩
  rw [integral_const_mul,integral_add (hd.const_mul _) hi,integral_const_mul]
  rfl

end Stage
end
end LSV.Calibration.V5
