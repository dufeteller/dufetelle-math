/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenOccupation
import DufetelleMath.MathematicalFinance.CIRTriangularComparison
import LSV.StrongExistence.CalibratedLogPriceIto

/-! Reconstruction on the same path space, with the original factor and price coefficients. -/

open Filter MeasureTheory ProbabilityTheory Set LSV
open LSV.HestonPreparation LSV.PositiveFactor.Scaffold
open scoped NNReal ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

local notation "State" => (ℝ × ℝ)
local notation "SpTime" => (ℝ × State)
variable {ν rate ξ T : ℝ} {A C : ℝ → ℝ → ℝ} {a ρ : ℝ × ℝ → ℝ}

namespace IsCIRFrozenField

variable (h : IsCIRFrozenField ν rate ξ A C a ρ)
include h

theorem price_sqrt (z : SpTime) (hz : 0 < z.2.2) :
    Real.sqrt (cirRepairedVariance a z) =
      calibratedLogPriceVolatility a (fun _ => 1) (fun u => u.2.2) z := by
  rw [calibratedLogPriceVolatility_formula _ _ _ _ (h.positive _).le hz.le,
    div_one,cirRepairedVariance,repairFactor_eq _ hz]

theorem price_drift (hT : 0 ≤ T) (w : Path T) (hw : ∀ t, 0 < (w t).2) (t : ℝ) :
    planarPathCoefficientIntegral (calibratedLogPriceDrift a (fun _ => 1)
      (fun z => z.2.2)) T hT t w =
      -planarPathCoefficientIntegral (cirRepairedVariance a) T hT t w / 2 := by
  unfold planarPathCoefficientIntegral
  rw [← integral_neg, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  let z : SpTime := (s,w (scalarTimeClamp T hT s))
  change calibratedLogPriceDrift a (fun _ => 1) (fun u => u.2.2) z =
    -cirRepairedVariance a z/2
  rw [calibratedLogPriceDrift_formula _ _ _ z (h.positive _).le zero_le_one
    (hw _).le,div_one,cirRepairedVariance,repairFactor_eq _ (hw _)]

omit h in
private theorem adapted (P : ProbabilityMeasure (Path T)) :
    StronglyAdapted (completedNatural T P) (fun t w => w t) := by
  intro t
  apply StronglyMeasurable.mono _ (le_relativeCompletedFiltration _ (planarNaturalPathFiltration T) t)
  exact ((planarPathPast_stronglyMeasurable_of_measurable t _
    (ContinuousMap.measurable_eval t).fst (fun _ _ he => congrArg Prod.fst (he t le_rfl))).prodMk
    (planarPathPast_stronglyMeasurable_of_measurable t _
    (ContinuousMap.measurable_eval t).snd (fun _ _ he => congrArg Prod.snd (he t le_rfl))))

/-- Realize the frozen SDE on the calibrated path law itself. Its continuous
first moment supplies all required occupation integrals. -/
theorem solution {d : OriginalLSVCoefficientValues} (hT : 0 < d.T) (hξ : 0 < ξ)
    {m : Icc (0 : ℝ) d.T → Measure State} (hm : HasCIRSpaceTimeLaw m)
    {R : Measure (Path d.T)} (hR : IsCIRInteriorLaw hT.le ξ ν rate A C R)
    (he : ∀ t, R.map (fun w => w t) = m t) :
    Nonempty (d.TriangularCorrelatedSolution hT.le (Ioi 0) a (fun _ => 1)
      (fun z => ξ^2/2*(ν-rate*z.2)) (fun z => ξ*Real.sqrt z.2)
      (fun z => z.2.2) (fun z => ρ (z.1,z.2.1)) R id) := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let : IsProbabilityMeasure R := hR.1
  let P : ProbabilityMeasure (Path d.T) := ⟨R,hR.1⟩
  let ℱ := completedNatural d.T P
  have : IsFiniteMeasure (occupation d.T hT.le P) := by unfold occupation; infer_instance
  have hi := h.integrable (cirOccupation_positive (hT := hT.le) (P := P) hR.2.1)
    (cirOccupation_integrable (P := P) hm he) hξ hR.2.2.choose
  obtain ⟨W,B,J,L,hW,hB,hWB,hJ,hL,heq⟩ :=
    positive_sde_from_compact_problem d hT _ _ _ _ h.variance_measurable
      (factor_measurable ξ) (drift_measurable ν rate ξ) h.corr_measurable
      (fun _ => mul_pos (h.positive _) (repairFactor_pos _))
      (fun _ => mul_pos (sq_pos_of_pos hξ) (repairFactor_pos _)) (fun _ => h.corr_bound _)
      P hi.1 hi.2 (h.martingale hξ hR) hR.2.1
  have hX := adapted P
  have hcomplete : relativeCompletedFiltration R ℱ = ℱ :=
    relativeCompletedFiltration_idempotent R _
  refine ⟨⟨ℱ,fun t => (hX t).measurable,hR.2.1,W,B,J,L,hW,hB,hWB,?_,?_,?_,?_⟩⟩
  · have hp := adapted_path_coefficient_progressive ℱ id hX _
      (calibratedLogPriceVolatility_measurable a (fun _ => 1) (fun z => z.2.2)
        h.measurable measurable_const measurable_snd.snd)
    exact hJ.congr_integrand_path_ae hcomplete
      (d.progressiveRealExtension_measurable hT.le ℱ _ hp)
      (hR.2.1.mono fun w hw => ae_of_all _ fun s => h.price_sqrt
        (_,w (scalarTimeClamp d.T hT.le s)) (hw _))
  · have hp := adapted_path_coefficient_progressive ℱ id hX (fun z => ξ*Real.sqrt z.2.2)
      (measurable_const.mul measurable_snd.snd.sqrt)
    refine hL.congr_integrand_path_ae hcomplete
      (d.progressiveRealExtension_measurable hT.le ℱ _ hp)
      (hR.2.1.mono fun w hw => ae_of_all _ fun s => ?_)
    let t := scalarTimeClamp d.T hT.le s
    change Real.sqrt (ξ^2*repairFactor (w t).2) = ξ*Real.sqrt (w t).2
    rw [repairFactor_eq _ (hw t),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hξ.le]
  · refine (heq.and hR.2.1).mono fun w hw t => ⟨?_,(hw.1 t).2.2⟩
    rw [id_eq,h.price_drift hT.le w hw.2,neg_div,← sub_eq_add_neg]
    exact (hw.1 t).2.1
  · refine ae_of_all _ fun w => ?_
    have hc : Continuous (fun s => ξ^2/2*(ν-rate*(w (scalarTimeClamp d.T hT.le s)).2)) := by
      fun_prop
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

end IsCIRFrozenField
end DufetelleMath.MathematicalFinance
