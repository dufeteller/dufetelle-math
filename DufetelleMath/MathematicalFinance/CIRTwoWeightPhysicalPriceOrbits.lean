import DufetelleMath.MathematicalFinance.CIRHeavyEvolutionPriceRegularity
import DufetelleMath.MathematicalFinance.CIRCenteredTranslatedEvolutionRegularity

/-! Passing finite price regularity from the light solution to the heavy local equation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTwoWeightPriceOrbitGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTwoWeightPriceOrbitGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j false : Type)
local notation "B" => (Lp ℝ ⊤ μ₁ : Type)
local notation "H" => (Lp ℝ 2 μ₁ : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "U" => (Lp V 2 τ : Type)
local notation "Uc" => (Lp Vc 2 τ : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "S" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j true τ d
local notation "P" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d false
local notation "Pc" => fun d : ℝ => cirCenteredGraph_priceShift hν hr j d false
local notation "Jc" => cirCenteredGraphMass hν hr j false
local notation "J₁" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ₁ 0)
local notation "Gc" => (zeroTraceTimeGraph (μ := τ) Jc 0 : Type)
local notation "G₁" => (zeroTraceTimeGraph (μ := τ) J₁ 0 : Type)
local notation "I" => Submodule.subtypeL (cirCenteredGraphSubmodule hν hr j false)

/-- The centered light equation and the local heavy equation with its rank
source have solutions with matching finite price regularity. -/
theorem exists_cirPhysicalTwoWeightPriceOrbits
    (a₀ D₀ c₀ L₀ σ₀ q₀ : Lp (Lp ℝ ⊤ μ₀) ⊤ τ) (a₁ D₁ c₁ L₁ σ₁ q₁ : W)
    (f₀ : ℕ → Lp (Lp ℝ 2 μ₀ × Lp ℝ 2 μ₀) 2 τ) (f₁ : ℕ → F) (n₀ n₁ : ℕ) (hn : n₁ ≤ n₀)
    (hC₀ : ∀ b ∈ ({a₀,D₀,c₀,L₀,σ₀,q₀} : Set (Lp (Lp ℝ ⊤ μ₀) ⊤ τ)), ContDiff ℝ n₀
      (fun d => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j false τ d b))
    (hC₁ : ∀ b ∈ ({a₁,D₁,c₁,L₁,σ₁,q₁} : Set W), ContDiff ℝ n₁ (fun d => S d b))
    (hF₀ : ∀ k < n₀, cirBochnerFluxHasWeakPriceDerivative j false (f₀ k) (f₀ (k+1)))
    (hF₁ : ∀ k < n₁, cirBochnerFluxHasWeakPriceDerivative j true (f₁ k) (f₁ (k+1)))
    (hI₀ : (zeroTraceEvolutionOfClass Jc
      (cirCenteredTranslatedBochnerForm hν hr ξ j false a₀ D₀ c₀ L₀ σ₀ q₀ 0)).IsInvertible)
    (hI₁ : (zeroTraceEvolutionOfClass J₁
      (cirBochnerTranslatedSpatialForm hν hr ξ j true false a₁ D₁ c₁ L₁ σ₁ q₁ 0)).IsInvertible) :
    let A₀ := zeroTraceEvolutionOfClass Jc (cirCenteredTranslatedBochnerForm hν hr ξ j false a₀ D₀ c₀ L₀ σ₀ q₀ 0)
    let A₁ := zeroTraceEvolutionOfClass J₁ (cirBochnerTranslatedSpatialForm hν hr ξ j true false a₁ D₁ c₁ L₁ σ₁ q₁ 0)
    let F₀ := cirCenteredTranslatedBochnerLoad hν hr j false L₀ σ₀ (f₀ 0) 0
    let F₁ (g : Gc) := cirBochnerTranslatedFluxLoad hν hr j true L₁ σ₁
      (f₁ 0+cirBochnerHeavyRankFluxPair hν hr j a₁ D₁ c₁ ((I).compLpL 2 τ g.val.1)) 0
    ∃ (g₀ : Gc) (g₁ : G₁), A₀ g₀ = F₀ ∧ A₁ g₁ = F₁ g₀ ∧
      ContDiff ℝ n₀ (fun d => cirCenteredZeroTracePriceShift hν hr j false d g₀) ∧
      ContDiff ℝ n₁ (fun d => cirZeroTracePriceShift hν hr j true d g₁) := by
  intro A₀ A₁ F₀ F₁
  let g₀ := A₀.inverse F₀
  have hg₀ : A₀ g₀ = F₀ := hI₀.self_apply_inverse F₀
  have hf₀ := (contDiff_cirBochnerFluxPriceOrbit_of_weakDerivativeChain hν hr j false f₀ n₀ hF₀).1
  have hs₀ := contDiff_cirCenteredPhysicalEvolutionOrbit hν hr ξ j false
    a₀ D₀ c₀ L₀ σ₀ q₀ (f₀ 0) g₀ n₀ hC₀ hf₀ hI₀ hg₀
  let g₁ := A₁.inverse (F₁ g₀)
  have hg₁ : A₁ g₁ = F₁ g₀ := hI₁.self_apply_inverse (F₁ g₀)
  have hs₁ := (contDiff_cirBochnerFluxPriceOrbit_of_weakDerivativeChain hν hr j true f₁ n₁ hF₁).1
  have hLight := hs₀.of_le (show (n₁ : ℕ∞ω) ≤ n₀ by exact_mod_cast hn)
  exact ⟨g₀,g₁,hg₀,hg₁,hs₀,contDiff_cirHeavyPhysicalEvolutionOrbit_of_light hν hr ξ j
    a₁ D₁ c₁ L₁ σ₁ q₁ (f₁ 0) g₀ g₁ n₁ hC₁ hs₁ hLight hI₁ hg₁⟩

end DufetelleMath.MathematicalFinance
