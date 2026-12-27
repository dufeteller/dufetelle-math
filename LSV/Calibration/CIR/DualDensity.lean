/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualAlgebra

/-!
# Uniform approximation by right-hand sides of solvable adjoint problems
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Dual

variable {a b v w : ℝ → ℝ} {k x y : ℝ}

variable {F G : Field} {n : ℤ}

variable {φ : Test}

theorem supported (hb : Continuous b) :
    Bdd (frozen (dates.indicator b)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hb.continuousOn (s := dates))
  refine ⟨(hb.measurable.indicator measurableSet_Icc).comp measurable_fst,|C|,abs_nonneg _,?_⟩
  intro z
  by_cases h : z.1 ∈ dates
  · rw [frozen,indicator_of_mem h]
    exact (Real.norm_eq_abs _).symm.trans_le ((hC _ h).trans (le_abs_self _))
  simp [frozen,indicator_of_notMem h]

theorem realize (ha : Bdd (frozen a)) (h : FiniteModes φ) :
    ∃ (U : Flow) (F : Field), Profile a U F ∧ ∀ z : domain, F z.val = φ z := by
  induction h with
  | one b hb n =>
    obtain ⟨U,hU⟩ := mode ha (supported hb)
      (fun t ht => indicator_of_notMem (fun hh => ht.not_ge hh.1) _) n
    refine ⟨U,_,hU,fun z => ?_⟩
    rw [source,indicator_of_mem z.property.1]
    rfl
  | plus _ _ h₁ h₂ =>
    obtain ⟨U,F,hU,hu⟩ := h₁
    obtain ⟨V,G,hV,hv⟩ := h₂
    exact ⟨_,_,hU.add hV,fun z => congrArg₂ (·+·) (hu z) (hv z)⟩

theorem approximate (ha : Bdd (frozen a)) (φ : Test) (hε : 0 < ε) :
    ∃ (U : Flow) (F : Field), Profile a U F ∧ ∀ z : domain, |F z.val - φ z| < ε := by
  obtain ⟨ψ,hψ⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    algebra separates φ ε hε
  obtain ⟨U,F,hU,h⟩ := realize ha (show FiniteModes ψ.val from ψ.property)
  refine ⟨U,F,hU,fun z => ?_⟩
  rw [h,← Real.norm_eq_abs]
  exact ((ψ.val-φ).norm_coe_le_norm z).trans_lt hψ

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
