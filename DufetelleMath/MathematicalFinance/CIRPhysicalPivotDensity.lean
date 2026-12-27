/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeightedEnergyGraph
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Density of the spatial CIR energy domain in the stationary physical pivot. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.MathematicalFinance

/-- The state observation from the physical closed energy graph has dense
range in the scalar pivot at either stationary weight. -/
theorem denseRange_cirClosedEnergyGraph_state {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    DenseRange (cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0) := by
  let μ := cirEnergyMeasure ν rate j heavy
  let H := Lp ℝ 2 μ
  let V := cirClosedEnergyGraph ν rate μ
  let S := cirClosedEnergyGraph_component ν rate μ 0
  let K := S.toLinearMap.range
  have hν₀ : 0 < ν := lt_trans zero_lt_one hν
  let d := cirEnergyDensity ν rate j heavy
  let U := {z : ℝ × ℝ | 0 < z.2}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hμ : μ = volume.withDensity (fun z => ENNReal.ofReal (d z)) := cirEnergyMeasure_eq_withDensity ν rate j heavy
  have hd : Measurable d := cirEnergyDensity_measurable ν rate j heavy
  have hd₀ := cirEnergyDensity_nonneg hν₀ hr j heavy
  obtain ⟨hdC,hdP⟩ := cirEnergyDensity_interior hν₀ hr j heavy
  have hK : Kᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    have hl : LocallyIntegrableOn (fun z => u z*d z) U volume := by
      have hm : MemLp u 2 (volume.withDensity (fun z => ENNReal.ofReal (d z))) := hμ ▸ Lp.memLp u
      have h := DufetelleMath.MeasureTheory.locallyIntegrableOn_div_of_weighted_memLp_two
        volume hU d (fun z => (d z)⁻¹) u hd hd.inv hd₀ hdC
        (hdC.inv₀ (fun z hz => (hdP z hz).ne')) (fun z hz => ⟨hdP z hz,inv_pos.mpr (hdP z hz)⟩) hm
      simpa only [div_inv_eq_mul] using h
    have hdistr : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ∈ U → u z*d z = 0 := by
      apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
      intro ψ hψ hComp hSupp
      let φ : cirInteriorTests := ⟨ψ,hψ,hComp,hSupp⟩
      let v : V := ⟨cirInteriorTestJetLinearMap ν rate μ φ,Submodule.le_topologicalClosure _ ⟨φ,rfl⟩⟩
      have hv : S v =ᵐ[μ] ψ := cirClosedEnergyGraph_component_on_test ν rate μ 0 φ
      have hi : inner ℝ (S v) u = 0 := (K.mem_orthogonal u).mp hu (S v) ⟨v,rfl⟩
      rw [L2.inner_def] at hi
      calc
        _ = ∫ z, ψ z*u z ∂volume.withDensity (fun z => ENNReal.ofReal (d z)) := by
          rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          apply integral_congr_ae
          exact ae_of_all _ fun z => by
            change ψ z • (u z*d z) = (ENNReal.ofReal (d z)).toReal • (ψ z*u z)
            rw [ENNReal.toReal_ofReal (show 0 ≤ d z from hd₀ z)]
            simp only [smul_eq_mul]
            ring
        _ = ∫ z, ψ z*u z ∂μ := congrArg (fun m => ∫ z, ψ z*u z ∂m) hμ.symm
        _ = ∫ z, inner ℝ (S v z) (u z) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hv] with z hz
          rw [hz,Real.inner_apply,mul_comm]
        _ = 0 := hi
    have hac : μ ≪ volume := hμ.symm ▸ withDensity_absolutelyContinuous volume _
    have he : u =ᵐ[μ] (0 : (ℝ × ℝ) → ℝ) := by
      filter_upwards [hac.ae_le hdistr,cirEnergyMeasure_ae_factor_pos hν j heavy] with z hz hpos
      exact (mul_eq_zero.mp (hz hpos)).resolve_right (hdP z hpos).ne'
    exact Lp.ext (he.trans (Lp.coeFn_zero ℝ 2 μ).symm)
  have hClosed : IsClosed (K.topologicalClosure : Set H) := K.isClosed_topologicalClosure
  let _ : CompleteSpace K.topologicalClosure := hClosed.completeSpace_coe
  have ht : K.topologicalClosure = ⊤ := Submodule.orthogonal_eq_bot_iff.mp
    ((Submodule.orthogonal_closure K).trans hK)
  rw [denseRange_iff_closure_range]
  change (K.topologicalClosure : Set H) = Set.univ
  rw [ht,Submodule.top_coe]

end DufetelleMath.MathematicalFinance
