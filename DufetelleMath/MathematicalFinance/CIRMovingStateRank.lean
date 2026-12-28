/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingInverseRankSection
import DufetelleMath.MathematicalFinance.CIRMovingStateMoment
import DufetelleMath.MathematicalFinance.CIRMovingDriftAt

/-! Lower-order feedback of the original first moment. It takes the
light state as input even when the target is the heavy pivot. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

theorem cirMovingComp_norm_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E →L[ℝ] F} {g : F →L[ℝ] G}
    {a b : ℝ} (hg : ‖g‖ ≤ a) (hf : ‖f‖ ≤ b) : ‖g.comp f‖ ≤ a*b :=
  (g.opNorm_comp_le f).trans (mul_le_mul hg hf (norm_nonneg _) ((norm_nonneg _).trans hg))

variable {ν rate B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  (d : CIRMovingDriftAt B) (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ rate/4)

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "W" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "Z" => (Lp ℝ 2 W : Type)
local notation "I" => cirMovingInverseRankSection hν hr j heavy α hb
local notation "T" => cirMovingRankSection hν hr j heavy α (by linarith)
local notation "c₀" => d.c
local notation "D₀" => d.D

private theorem meas_inv : Measurable (fun x => ν/2*c₀ x) :=
  measurable_const.mul d.smooth_c.continuous.measurable

private theorem meas_dir : Measurable (fun x => D₀ x-ν/2*c₀ x) :=
  d.smooth_D.continuous.measurable.sub (meas_inv d)

local notation "P" => cirMovingPriceMap μ (meas_inv d) (d.rank_inverse_bound hν)
local notation "Q" => cirMovingPriceMap μ (meas_dir d) (d.rank_direct_bound hν)

/-- A price moment lifts to the normalized current with an inverse-root
term and a direct-root term. -/
noncomputable def cirMovingStateRankLift : Z →L[ℝ] H := (P).comp I + (Q).comp T

local notation "L" => cirMovingStateRankLift hν hr j heavy d α hb

theorem cirMovingStateRankLift_ae (g : Z) :
    L g =ᵐ[μ] fun z =>
      (ν/2*c₀ z.1)*(g z.1 * cirMovingInverseRankProfile ν rate α z.2) +
      (D₀ z.1-ν/2*c₀ z.1)*(g z.1 * cirMovingRankProfile ν rate α z.2) := by
  filter_upwards [Lp.coeFn_add (P (I g)) (Q (T g)),
    cirMovingPriceMap_ae μ (meas_inv d) (d.rank_inverse_bound hν) (I g),
    cirMovingPriceMap_ae μ (meas_dir d) (d.rank_direct_bound hν) (T g),
    cirMovingInverseRankSection_ae hν hr j heavy α hb g,
    cirMovingRankSection_ae hν hr j heavy α (by linarith) g] with z h hP hQ hI hT
  change (P (I g) + Q (T g)) z = _
  rw [h,Pi.add_apply,hP,hQ,hI,hT]

noncomputable def cirMovingStateRankBudget (B : ℝ) :=
  (ν/2*B*cirMovingRankSectionBound hν hr heavy true +
    (B+ν/2*B)*cirMovingRankSectionBound hν hr heavy false)*Real.sqrt (1+1/ν)

/-- The input weight can be chosen independently of the output weight.
For the heavy load one uses sourceHeavy = false and heavy = true. -/
noncomputable def cirMovingStateRank (sourceHeavy : Bool) :
    Lp ℝ 2 (cirEnergyMeasure ν rate j sourceHeavy) →L[ℝ] H :=
  (L).comp (cirMovingStateMoment hν hr j sourceHeavy α ha)

theorem norm_cirMovingStateRank_le (sourceHeavy : Bool) :
    ‖cirMovingStateRank hν hr j heavy d α ha hb sourceHeavy‖ ≤
      cirMovingStateRankBudget hν hr heavy B := by
  obtain ⟨hi,ht⟩ := norm_cirMovingRankSections_le hν hr j heavy α ha hb
  have hp := cirMovingComp_norm_le (norm_cirMovingPriceMap_le μ (meas_inv d)
    (d.rank_inverse_bound hν)) hi
  have hq := cirMovingComp_norm_le (norm_cirMovingPriceMap_le μ (meas_dir d)
    (d.rank_direct_bound hν)) ht
  exact cirMovingComp_norm_le ((norm_add_le _ _).trans (add_le_add hp hq))
    (norm_cirMovingStateMoment_le hν hr j sourceHeavy α ha)

end DufetelleMath.MathematicalFinance
