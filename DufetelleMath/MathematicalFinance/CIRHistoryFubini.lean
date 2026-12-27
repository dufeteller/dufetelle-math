/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeEnergyOperator
import LSV.PlanarPathCoefficientIntegral

/-! Fubini's identity for a time increment of a path integral under a finite history law. -/

open MeasureTheory Set

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "Traj" => C(Θ,ℝ × ℝ)

/-- Integrability on the time-path product for a bounded Borel coefficient. -/
private theorem cirHistoryProduct_integrable (hT : 0 ≤ T) (R : Measure Traj) [IsFiniteMeasure R]
    (G : ℝ × (ℝ × ℝ) → ℝ) (hm : Measurable G) {K : ℝ} (hb : ∀ z, ‖G z‖ ≤ K) (u : ℝ) :
    Integrable (fun z : ℝ × Traj => G (z.1,z.2 (LSV.scalarTimeClamp T hT z.1)))
      ((volume.restrict (Ioc 0 u)).prod R) := by
  have hm' : Measurable (fun z : ℝ × Traj => G (z.1,z.2 (LSV.scalarTimeClamp T hT z.1))) :=
    hm.comp (measurable_fst.prodMk (by fun_prop))
  exact Integrable.of_bound hm'.aestronglyMeasurable K (ae_of_all _ fun _ => hb _)

/-- The primitive is integrable under every finite law on planar paths. -/
theorem cirHistoryPrimitive_integrable (hT : 0 ≤ T) (R : Measure Traj) [IsFiniteMeasure R]
    (G : ℝ × (ℝ × ℝ) → ℝ) (hm : Measurable G) {K : ℝ} (hb : ∀ z, ‖G z‖ ≤ K) (u : ℝ) :
    Integrable (LSV.planarPathCoefficientIntegral G T hT u) R :=
  (cirHistoryProduct_integrable hT R G hm hb u).integral_prod_right

/-- Translating the increment to start at zero commutes with averaging over paths. -/
theorem cirHistoryFubini (hT : 0 ≤ T) (R : Measure Traj) [IsFiniteMeasure R]
    (G : ℝ × (ℝ × ℝ) → ℝ) (hm : Measurable G) {K : ℝ} (hb : ∀ z, ‖G z‖ ≤ K)
    (s t : Θ) (hst : s ≤ t) :
    (∫ w, LSV.planarPathCoefficientIntegral G T hT t.val w ∂R) -
      (∫ w, LSV.planarPathCoefficientIntegral G T hT s.val w ∂R) =
    ∫ u in Ioc 0 (t.val - s.val), ∫ w, G (s.val+u,w (clampTimeInterval hT (s.val+u))) ∂R := by
  have hclamp : LSV.scalarTimeClamp T hT = clampTimeInterval hT := by
    ext u
    change max 0 (min T u) = max 0 (min u T)
    rw [min_comm]
  let g (u : ℝ) := ∫ w, G (u,w (LSV.scalarTimeClamp T hT u)) ∂R
  have hi (u : Θ) : IntervalIntegrable g volume 0 u.val :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le u.property.1).mpr
      (cirHistoryProduct_integrable hT R G hm hb u.val).integral_prod_left
  have he (u : Θ) : (∫ w, LSV.planarPathCoefficientIntegral G T hT u.val w ∂R) =
      ∫ r in (0 : ℝ)..u.val, g r := by
    rw [intervalIntegral.integral_of_le u.property.1]
    have h := cirHistoryProduct_integrable hT R G hm hb u.val
    exact (integral_prod_symm _ h).symm.trans (integral_prod _ h)
  rw [he t,he s,intervalIntegral.integral_interval_sub_left (hi t) (hi s),← hclamp,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr (show s.val ≤ t.val from hst))]
  change (∫ u in s.val..t.val, g u) = ∫ u in (0 : ℝ)..t.val-s.val, g (s.val + u)
  rw [intervalIntegral.integral_comp_add_left g s.val,add_zero,add_sub_cancel]

end DufetelleMath.MathematicalFinance
