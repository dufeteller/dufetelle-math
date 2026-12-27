/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityPolarization

/-!
# The state of (38) and its two probability kernels
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Rigidity
variable {α : Type*} [MeasurableSpace α] {A B : Measure α} {p : α → ℝ}

variable {K S : Measure ℝ} {Γ : Measure (ℝ × ℝ)}


open ProbabilityTheory
variable {Y : Measure α} [IsProbabilityMeasure Y] {κ σ : Kernel α ℝ}
  [IsMarkovKernel κ] [IsMarkovKernel σ] {m : α → ℝ}


theorem covariance_of_tests (h : ∀ᵐ z ∂Y, Bias (κ z) (σ z) (m z))
    (ht : TestsAgree (Y.bind (σ.prod κ)) ((Y.bind σ).prod (Y.bind κ))) :
    Covariance Y κ σ := by
  have ha : Lives (Y.bind κ) := (Measure.ae_comp_iff (by measurability)).mpr
    (h.mono fun _ hz => hz.lives)
  have hb : Lives (Y.bind σ) := (Measure.ae_comp_iff (by measurability)).mpr
    (h.mono fun _ hz => hz.biased)
  have hg : Interior (Y.bind (σ.prod κ)) := by
    refine (Measure.ae_comp_iff (by measurability)).mpr ?_
    filter_upwards [h] with z hz
    rw [Kernel.prod_apply]
    exact support hz.biased hz.lives
  have he := ht.symmetry hg (support hb ha)
  rw [(projections Y κ σ).2.2,Measure.prod_swap] at he
  exact he

abbrev State := ProbabilityMeasure ℝ × ℝ

def ordinary : Kernel State ℝ :=
  ⟨fun z => z.1.toMeasure,measurable_subtype_coe.comp measurable_fst⟩

instance : IsMarkovKernel ordinary := ⟨fun z => z.1.property⟩

def raw (z : State) := (ENNReal.ofReal z.2)⁻¹ • tilt (ordinary z) id

theorem raw_meas : Measurable raw := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [raw,Measure.smul_apply,smul_eq_mul]
  exact measurable_snd.ennreal_ofReal.inv.mul (tilt_meas ordinary measurable_id hE)

def biased : Kernel State ℝ :=
  ⟨fun z => if raw z univ = 1 then raw z else Measure.dirac 1,
    raw_meas.ite (measurableSet_eq_fun
      ((Measure.measurable_coe MeasurableSet.univ).comp raw_meas) measurable_const)
      measurable_const⟩

instance : IsMarkovKernel biased := by
  constructor
  intro z
  change IsProbabilityMeasure (if raw z univ = 1 then raw z else Measure.dirac 1)
  split
  · exact ⟨by assumption⟩
  infer_instance

def Admissible (z : State) :=
  Lives (ordinary z) ∧ Integrable id (ordinary z) ∧ z.2 = ∫ y, y ∂ordinary z

theorem Admissible.bias {z : State} (h : Admissible z) : Bias (ordinary z) (biased z) z.2 := by
  obtain ⟨hl,hi,he⟩ := h
  have hn : 0 ≤ᵐ[ordinary z] id := hl.mono fun _ hx => hx.le
  have hp : 0 < z.2 := by
    rw [he]
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro hu
    obtain ⟨x,hx,hx'⟩ := (((integral_eq_zero_iff_of_nonneg_ae hn hi).mp hu.symm).and hl).exists
    exact hx'.ne' hx
  have hh : tilt (ordinary z) id univ = ENNReal.ofReal z.2 := by
    rw [tilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,he]
    exact (ofReal_integral_eq_lintegral_ofReal hi hn).symm
  have ha := (ENNReal.ofReal_pos.mpr hp).ne'
  have hu : raw z univ = 1 := by
    rw [raw,Measure.smul_apply,smul_eq_mul,hh,ENNReal.inv_mul_cancel ha ENNReal.ofReal_ne_top]
  have hb : biased z = raw z := ite_eq_left hu
  refine ⟨hl,hp,?_⟩
  rw [hb,raw,smul_smul,ENNReal.mul_inv_cancel ha ENNReal.ofReal_ne_top,one_smul]


/-- Rigidity at a single good base point. The probes only require diagonal
covariances for a countable family of compact smooth tests and their sums. -/
theorem point_mass (Y : Measure State) [IsProbabilityMeasure Y]
    (ha : ∀ᵐ z ∂Y, Admissible z) (hi : Integrable id (Y.bind ordinary))
    (ht : TestsAgree (Y.bind (biased.prod ordinary))
      ((Y.bind biased).prod (Y.bind ordinary))) :
    Y = Measure.dirac (⟨Y.bind ordinary,by infer_instance⟩,∫ y, y ∂Y.bind ordinary) := by
  have hb : ∀ᵐ z ∂Y, Bias (ordinary z) (biased z) z.2 := ha.mono fun _ hz => hz.bias
  have hv := covariance_of_tests hb ht
  have he := hv.rigidity hb hi measurable_snd
  let z : State := (⟨Y.bind ordinary,by infer_instance⟩,∫ y, y ∂Y.bind ordinary)
  have hh : ∀ᵐ x ∂Y, x = z :=
    he.mono fun x hx => Prod.ext (ProbabilityMeasure.toMeasure_injective hx.1) hx.2.1
  calc
    Y = Y.map id := Measure.map_id.symm
    _ = Y.map (fun _ => z) := Measure.map_congr hh
    _ = Measure.dirac z := by rw [Measure.map_const,measure_univ,one_smul]

end Rigidity

end
end LSV.Calibration.CIR
