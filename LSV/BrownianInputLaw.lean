/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.BrownianFiniteLaws
import LSV.ContinuousPathLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {T : ℝ} {hT : 0≤T} {μ : Measure Ω} {ν : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
  {𝒢 : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω')}
  {W : Icc (0:ℝ) T → Ω → ℝ} {V : Icc (0:ℝ) T → Ω' → ℝ}

/-- Brownian continuous-path versions have the same Borel law. -/
theorem FiniteHorizonBrownian.path_identDistrib
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (hV : FiniteHorizonBrownian T hT ν 𝒢 V)
    (B : Ω → C(Icc (0:ℝ) T,ℝ)) (hB : Measurable B)
    (hb : ∀ᵐ ω ∂μ,∀ t,B ω t=W t ω)
    (C : Ω' → C(Icc (0:ℝ) T,ℝ)) (hC : Measurable C)
    (hc : ∀ᵐ ω ∂ν,∀ t,C ω t=V t ω) : IdentDistrib B C μ ν :=
  continuousPath_identDistrib_of_versions μ ν T _ _
    (hW.process_identDistrib hV) B hB hb C hC hc

/-- Initial data measurable at time zero are independent of the Brownian
path as a continuous-path-valued random variable. -/
theorem FiniteHorizonBrownian.indep_initial_path
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (ξ : Ω → ℝ) (hξ : Measurable[ℱ ⟨0,le_rfl,hT⟩] ξ)
    (B : Ω → C(Icc (0:ℝ) T,ℝ))
    (hb : ∀ᵐ ω ∂μ,∀ t,B ω t=W t ω) : IndepFun ξ B μ :=
  indepFun_continuousPath_of_version μ T ξ _ (hW.indep_initial_process ξ hξ) B hb

/-- Every admissible initial/Brownian pair has the same input law as any
other pair with the same initial law. Independence is proved from the
filtration, rather than added as a new assumption; no initial moment is needed. -/
theorem FiniteHorizonBrownian.input_identDistrib
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (hV : FiniteHorizonBrownian T hT ν 𝒢 V)
    (ξ : Ω → ℝ) (hξ : Measurable[ℱ ⟨0,le_rfl,hT⟩] ξ)
    (ζ : Ω' → ℝ) (hζ : Measurable[𝒢 ⟨0,le_rfl,hT⟩] ζ)
    (hξη : IdentDistrib ξ ζ μ ν)
    (B : Ω → C(Icc (0:ℝ) T,ℝ)) (hB : Measurable B)
    (hb : ∀ᵐ ω ∂μ,∀ t,B ω t=W t ω)
    (C : Ω' → C(Icc (0:ℝ) T,ℝ)) (hC : Measurable C)
    (hc : ∀ᵐ ω ∂ν,∀ t,C ω t=V t ω) :
    IdentDistrib (fun ω => (ξ ω,B ω)) (fun ω => (ζ ω,C ω)) μ ν := by
  have hmξ := hξ.mono (ℱ.le _) le_rfl
  have hmζ := hζ.mono (𝒢.le _) le_rfl
  refine ⟨(hmξ.prodMk hB).aemeasurable,(hmζ.prodMk hC).aemeasurable,?_⟩
  rw [(hW.indep_initial_path ξ hξ B hb).map_prod_eq_prod_map_map
      hmξ.aemeasurable hB.aemeasurable,
    (hV.indep_initial_path ζ hζ C hc).map_prod_eq_prod_map_map
      hmζ.aemeasurable hC.aemeasurable,
    hξη.map_eq,(hW.path_identDistrib hV B hB hb C hC hc).map_eq]

/-- The law identity in the form needed by measurable solution transport. -/
theorem FiniteHorizonBrownian.input_hasLaw
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (hV : FiniteHorizonBrownian T hT ν 𝒢 V)
    (ξ : Ω → ℝ) (hξ : Measurable[ℱ ⟨0,le_rfl,hT⟩] ξ)
    (ζ : Ω' → ℝ) (hζ : Measurable[𝒢 ⟨0,le_rfl,hT⟩] ζ)
    (hξη : IdentDistrib ξ ζ μ ν)
    (B : Ω → C(Icc (0:ℝ) T,ℝ)) (hB : Measurable B)
    (hb : ∀ᵐ ω ∂μ,∀ t,B ω t=W t ω)
    (C : Ω' → C(Icc (0:ℝ) T,ℝ)) (hC : Measurable C)
    (hc : ∀ᵐ ω ∂ν,∀ t,C ω t=V t ω) :
    HasLaw (fun ω => (ζ ω,C ω)) (μ.map (fun ω => (ξ ω,B ω))) ν := by
  have h := hW.input_identDistrib hV ξ hξ ζ hζ hξη B hB hb C hC hc
  exact ⟨h.aemeasurable_snd,h.map_eq.symm⟩

/-- Any measurable initial state is independent of the continuous Brownian
path. Testing a real indicator suffices for each event of the state. -/
theorem FiniteHorizonBrownian.indep_initial_path_measurable {E : Type*} [MeasurableSpace E]
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (ξ : Ω → E) (hξ : Measurable[ℱ ⟨0, le_rfl, hT⟩] ξ)
    (B : Ω → C(Icc (0 : ℝ) T, ℝ)) (hb : ∀ᵐ ω ∂μ, ∀ t, B ω t = W t ω) :
    IndepFun ξ B μ := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A S hA hS
  let I : Ω → ℝ := (ξ ⁻¹' A).indicator (fun _ => 1)
  have hI : Measurable[ℱ ⟨0, le_rfl, hT⟩] I := measurable_const.indicator (hξ hA)
  have he : I ⁻¹' ({1} : Set ℝ) = ξ ⁻¹' A := by
    ext ω
    by_cases hω : ω ∈ ξ ⁻¹' A
    · simp [I, hω]
    · simp [I, hω]
  have h := (hW.indep_initial_path I hI B hb).measure_inter_preimage_eq_mul
    ({1} : Set ℝ) S (measurableSet_singleton 1) hS
  simpa only [he] using h

/-- Joint initial/Brownian laws agree for arbitrary measurable initial
states with the same law. -/
theorem FiniteHorizonBrownian.input_identDistrib_measurable {E : Type*} [MeasurableSpace E]
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (hV : FiniteHorizonBrownian T hT ν 𝒢 V)
    (ξ : Ω → E) (hξ : Measurable[ℱ ⟨0,le_rfl,hT⟩] ξ)
    (ζ : Ω' → E) (hζ : Measurable[𝒢 ⟨0,le_rfl,hT⟩] ζ)
    (hξη : IdentDistrib ξ ζ μ ν)
    (B : Ω → C(Icc (0:ℝ) T,ℝ)) (hB : Measurable B)
    (hb : ∀ᵐ ω ∂μ,∀ t,B ω t=W t ω)
    (C : Ω' → C(Icc (0:ℝ) T,ℝ)) (hC : Measurable C)
    (hc : ∀ᵐ ω ∂ν,∀ t,C ω t=V t ω) :
    IdentDistrib (fun ω => (ξ ω,B ω)) (fun ω => (ζ ω,C ω)) μ ν := by
  have hmξ := hξ.mono (ℱ.le _) le_rfl
  have hmζ := hζ.mono (𝒢.le _) le_rfl
  refine ⟨(hmξ.prodMk hB).aemeasurable,(hmζ.prodMk hC).aemeasurable,?_⟩
  rw [(hW.indep_initial_path_measurable ξ hξ B hb).map_prod_eq_prod_map_map
      hmξ.aemeasurable hB.aemeasurable,
    (hV.indep_initial_path_measurable ζ hζ C hc).map_prod_eq_prod_map_map
      hmζ.aemeasurable hC.aemeasurable,
    hξη.map_eq,(hW.path_identDistrib hV B hB hb C hC hc).map_eq]

end
end LSV
