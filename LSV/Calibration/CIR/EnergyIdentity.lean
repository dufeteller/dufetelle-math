/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Balance
import LSV.Calibration.CIR.EntropyAction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The finite-rank energy identity (4.6) for the weighted and plain schemes
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ)

variable (B : Barrier J.A.P J.A.U) (u : ℝ → ι → ℝ)

def dissipationRate (s : J.D.Time) :=
  J.heat u s + (J.D.temp J.m s).val *
    (∫ x, J.A.production J.D J.m B (s,J.dualPath u s,x) ∂(J.Z.Q s : Measure ℝ)) +
    ∫ x, J.A.vertical B (J.D.temp J.m s,J.dualPath u s,x) ∂(J.Z.Q s : Measure ℝ)

theorem flux_eq : J.flux u = J.dissipationRate B u := by
  funext s
  rw [flux,dissipationRate,(J.A.average_production J.D J.m B _ s _).2,add_assoc]

variable (eq : V5.PriceEquation J.D.a J.D.T J.Z.Q) (hu : Continuous u) (hs : J.Solves u J.D.T)
include eq hu hs

theorem energy_increment (τ t : J.D.Time) (hle : τ.val ≤ t.val) :
    IntegrableOn (J.extend (J.dissipationRate B u)) (Icc τ.val t.val) ∧
    J.energy u t - J.energy u τ =
      ∫ s in Ioc τ.val t.val, J.extend (J.dissipationRate B u) s := by
  rw [← J.flux_eq]
  exact J.balance u eq hu hs _ _ hle

/-- Integrated balance, absolute continuity and the a.e. derivative on every
strip. The optimizer occurs only through its values. -/
theorem energy_identity (τ t : J.D.Time) (hle : τ.val ≤ t.val) :
    let E := J.extend (J.energy u)
    let G := J.extend (J.dissipationRate B u)
    AbsolutelyContinuousOnInterval E τ.val t.val ∧
    (∀ᵐ r ∂volume.restrict (Ioo τ.val t.val), HasDerivAt E (G r) r) ∧
    IntegrableOn G (Icc τ.val t.val) ∧
    J.energy u t - J.energy u τ = ∫ s in Ioc τ.val t.val, G s := by
  intro E G
  have he := J.energy_increment B u eq hu hs τ t hle
  have hi : IntervalIntegrable G volume τ.val t.val :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr he.1
  have hτ : τ.val ∈ uIcc τ.val t.val := left_mem_uIcc
  have hf : EqOn (fun r => J.energy u τ + ∫ s in τ.val..r, G s) E (uIcc τ.val t.val) := by
    rw [uIcc_of_le hle]
    intro r hr
    have hh : r ∈ Ioc 0 J.D.T := ⟨τ.2.1.trans_le hr.1,hr.2.trans t.2.2⟩
    have ha := (J.energy_increment B u eq hu hs τ ⟨r,hh⟩ hr.1).2
    simp only [E,extend,hh,dite_true,intervalIntegral.integral_of_le hr.1]
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp ha).symm
  refine ⟨?_,?_,he⟩
  · have hc : AbsolutelyContinuousOnInterval (fun _ => J.energy u τ) τ.val t.val :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral hτ)).congr hf
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hi.ae_hasDerivAt_integral] with r hr h
    have ho : Ioo τ.val t.val ⊆ uIcc τ.val t.val := by rw [uIcc_of_le hle]; exact Ioo_subset_Icc_self
    refine ((h (ho hr) _ hτ).const_add (J.energy u τ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hst
    exact (hf (ho hst)).symm

end Scheme

end
end LSV.Calibration.CIR
