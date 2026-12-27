/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Physical

/-!
# First moments and physical conditional means on the limiting fibres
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


open Physical

theorem first_convergence :
    Tendsto (fun n => ∫ z, |first (L.pn n) z-first L.p z| ∂(D.model P).base)
      atTop (𝓝 0) :=
  LSV.marginal_L1_tendsto _ _ L.weighted_density.2.1
    L.weighted_density.1 L.weighted_density.2.2

theorem dates (D : Market) (P : Parameters) :
    ∀ᵐ z ∂(D.model P).base, z.1 ∈ Ioc 0 D.T := by
  rw [Model.base_eq]
  exact Measure.quasiMeasurePreserving_fst.ae (D.model P).ae_clock

theorem marginal_eq :
    Physical.marginal L.p =ᵐ[(D.model P).base] F.q.q := by
  have hi (n) : Integrable (Physical.marginal (L.pn n)) (D.model P).base :=
    (L.density.2.1 n).integral_prod_left
  have hj : Integrable (Physical.marginal L.p) (D.model P).base :=
    L.density.1.integral_prod_left
  obtain ⟨ns,_,hae⟩ := LSV.exists_subsequence_ae_of_L1 _ _ hi hj
    (LSV.marginal_L1_tendsto _ _ L.density.2.1 L.density.1 L.density.2.2)
  filter_upwards [hae,dates D P] with z hz ht
  exact tendsto_nhds_unique hz (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (F.marginal (L.σ (ns n)) ht z.2).2.symm))

theorem identify :
    (∀ᵐ z ∂(D.model P).base, mean L.p z = first L.p z / F.q.q z) ∧
    ((fun z => z.2*L.p z / mean L.p z.1) =ᵐ[(D.model P).cylinder] tilted L.p) := by
  obtain ⟨hm,hf⟩ := completedConditionalMoment_ae_identification L.p Prod.snd L.measurable
    measurable_snd L.density.1 L.limit_nonnegative
    ((D.model P).ae_domain.mono fun _ hz _ => hz.2) L.weighted_density.1
  refine ⟨?_,hf⟩
  filter_upwards [hm,L.marginal_eq,dates D P] with z hz hq ht
  have hp : 0 < F.q.q z := F.q.positive _ ht _
  rw [← hq] at hp ⊢
  exact hz hp.ne'

theorem tilted_limit :
    Strong (D.model P).cylinder (fun n => tilted (L.pn n)) (tilted L.p) := by
  simp_rw [← calibrated_eq D P]
  exact L.calibrated.1

theorem mean_subsequence :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ z ∂(D.model P).base,
      Tendsto (fun n => first (L.pn (k n)) z / F.q.q z) atTop (𝓝 (mean L.p z)) := by
  have hi (n) : Integrable (first (L.pn n)) (D.model P).base :=
    (L.weighted_density.2.1 n).integral_prod_left
  have hj : Integrable (first L.p) (D.model P).base :=
    L.weighted_density.1.integral_prod_left
  obtain ⟨k,hk,hae⟩ := LSV.exists_subsequence_ae_of_L1 _ _ hi hj L.first_convergence
  refine ⟨k,hk,?_⟩
  filter_upwards [hae,L.identify.1] with z hz he
  rw [he]
  exact hz.div_const _

end Limit

end Sequence

end
end LSV.Calibration.CIR
