/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CutRoot
import LSV.Calibration.CIR.FibreProfile

/-!
# The little-o estimate for the actual endpoint errors on a strip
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

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}


variable {L}
theorem Fibre.profile_loss (h : L.Fibre z) {B : Profile P.ν}
    (hu : B.u =ᵐ[ray] fun y => L.conditional (z,y)) (hm : B.M = mean L.p z) (r : ℝ) :
    L.lossDensity r z = F.q.q z * B.loss r := by
  have he : L.cut r z = B.approx r := by
    unfold cut Profile.approx
    congr 1
    apply integral_congr_ae
    filter_upwards [hu,h.horizontal] with y hy hh
    rw [hh,Profile.tilted,hy,hm]
    rfl
  unfold lossDensity defect Profile.loss
  rw [he,hm]
  ring

theorem Energy.loss_limit (h : L.Energy .factor .plain G) (S : Strip D) :
    Tendsto (fun r => (∫ z, L.lossDensity r z ∂S.area) / r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨l,b,_,hb,hq⟩ := S.prices F
  have hi := (h.plain_vertical S).integral_prod_left
  have hh := h.profiles S
  have hf := ae_mono (S.le_base P) L.fibres
  simp_rw [← integral_div]
  suffices ht : Tendsto (fun r => ∫ z, L.lossDensity r z / r ∂S.area) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ × ℝ, (0:ℝ) ∂S.area)) by simpa only [MeasureTheory.integral_zero] using ht
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z => b * (2/P.ν^2 * ∫ y, 4*y^P.ν*G (z,y)^2 ∂ray))
    (Eventually.of_forall fun r => ((L.lossDensity_measurable r).div_const r).aestronglyMeasurable)
    _ ((hi.const_mul _).const_mul _)
  · filter_upwards [hf,hh] with z hz hp
    obtain ⟨B,hu,hm,_⟩ := hp
    simp_rw [hz.profile_loss hu hm,mul_div_assoc]
    simpa only [mul_zero] using B.loss_limit.const_mul (F.q.q z)
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  filter_upwards [hf,hh,S.ae] with z hz hp hs
  obtain ⟨B,hu,hm,he⟩ := hp
  rw [hz.profile_loss hu hm,mul_div_assoc,norm_mul,Real.norm_of_nonneg hz.positive.le,← he]
  exact mul_le_mul (hq z hs).2 ((B.loss_bound hr).trans
    (mul_le_mul_of_nonneg_left (B.edge_bound _) (by positivity))) (norm_nonneg _) hb.le
end Limit

end Sequence

end
end LSV.Calibration.CIR
