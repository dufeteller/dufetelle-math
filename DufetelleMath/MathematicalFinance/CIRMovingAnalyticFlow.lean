/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingVariationBounds
import DufetelleMath.MathematicalFinance.CIRMovingLinearFamily
import Foundations.Analysis.AffineFormTerminal
import DufetelleMath.MathematicalFinance.CIRMovingFrozenEvolution

/-! Analytic dependence of the actual homogeneous evolution on the scalar calibration increments. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open scoped Topology
open InnerProductSpace TopologicalSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate a₀ a₁ r B ξ T ε : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "Θ" => Icc (0:ℝ) T
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "α[" t "]" => R-L*((t):ℝ)
local notation "U[" t "]" => cirMovingPriceCorrection hν hr (j:ℝ) false (d t)

noncomputable local instance parameterFormGroup : NormedAddCommGroup (V →L[ℝ] Y) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

local notation "E" => cirMovingLightLocalPath hν hr j s d (ξ := ξ)
local notation "K" => cirMovingIncrementBudget hν hr false B a₁ ξ
local notation "C" => Real.sqrt (rate/ν)*cirHardyMultiplierBudget ν rate false
local notation "M₀" => cirMovingLightFormBudget hν hr a₀ a₁ r B ξ
local notation "M₁" => cirMovingRankLoadBudget hν hr false a₁ B

variable {D₀ E₀ : Type} [NormedAddCommGroup D₀] [NormedSpace ℝ D₀]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {c : ℝ}
  (m : ∀ z : E₀, Icc (0:ℝ) T → CIRMovingIncrementAt (c * ‖z‖))
local notation "Var[" z "," t "]" => cirMovingFrozenVariation hν hr j (s t) ξ (d t) (α[t]) (m z t)
local notation "A[" w "," t "]" => cirMovingFrozenForm hν hr j false (s t) ξ (d t) (α[t]) (w t)
local notation "cl" => clampTimeInterval hT
local notation "Op" => (H →L[ℝ] H)

/-- Analytic dependence of each operator of the actual homogeneous flow.
The choice of certificates for the increments may depend on the market. -/
def HasCIRMovingAnalyticFlow (g : D₀ → E₀) (y : D₀) (F : D₀ → ℝ → ℝ → Op) (ε : ℝ) : Prop :=
  (∀ᶠ p in 𝓝 y, ∃ w : Θ → CIRMovingIncrementAt ε,
    (∀ t, (m (g p) t).p = (w t).p ∧ (m (g p) t).q = (w t).q) ∧
      IsPivotFormFlow S (fun t => A[w,cl t]) (F p)) →
  ∀ i k : ℝ, i ≤ k → AnalyticAt ℝ (fun p => F p i k) y

include hT' in
theorem cirMovingFrozenFlow_analyticAt (hξ : 0 < ξ)
    (ht : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε)
    (hs : HasCIRMovingPricePath s d) (hm : IsCIRMovingLinearFamily («C»:=c) m)
    {g : D₀ → E₀} {y : D₀} (hg : AnalyticAt ℝ g y) (F : D₀ → ℝ → ℝ → Op) :
    HasCIRMovingAnalyticFlow (c:=c) (ξ:=ξ) hν hr j s d hT m g y F ε := by
  intro hf i k hik
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μe) := inferInstance
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  let _ : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μe))
  let θ (u : ℝ) := cl (i+u)
  have hc : Continuous θ := (clampTimeInterval hT).continuous.comp (continuous_const.add continuous_id)
  have hκ : 0 < κ := cirMovingPrincipalCoercivity_pos (s (θ 0)).positive (s (θ 0)).gap hξ
  have hβ : 0 ≤ β := le_max_left _ _
  have eq (z : E₀) (w : Θ → CIRMovingIncrementAt ε)
      (hw : ∀ t, (m z t).p = (w t).p ∧ (m z t).q = (w t).q) (t : Θ) :
      E t + Var[z,t] = A[w,t] :=
    cirMovingFrozenForm_congr hν hr j (s t) ξ (d t) (α[t]) (m z t) (w t) (hw t).1 (hw t).2
  refine analyticAt_terminal_of_affine_forms (sub_nonneg.mpr hik) S
    (cirClosedEnergyGraph_state_injective hν hr (j:ℝ) false)
    (denseRange_cirClosedEnergyGraph_state hν hr (j:ℝ) false)
    (fun u => E (θ u)) (fun z u => Var[z,θ u]) ?_ ?_ ?_ (M:=M₀+M₁)
    (fun u => norm_cirMovingLightLocalPath_le hν hr j s d hT' (θ u))
    («K»:=c*K*(1+B*C)) ?_ hg («κ»:=κ/4) (k:=2*β) (by positivity) (by positivity) ?_ ?_
  · intro u v
    exact (((continuous_cirMovingLightLocalPath_apply hν hr j s d hT hT' hs u).clm_apply
      (continuous_const (y:=v))).comp hc).measurable
  · intro z u v
    exact ((continuous_cirMovingFrozenVariation_pair hν hr j s d hT hT' (m z)
      hs (hm.regular z) u v).comp hc).measurable
  · intro t x y r
    exact cirMovingFrozenVariation_linear hν hr j (s (θ t)) ξ (d (θ t)) (α[θ t])
      (m (x+r • y) (θ t)) (m x (θ t)) (m y (θ t)) r
      (hm.price _ x y r) (hm.slope _ x y r) (hm.mixed _ x y r)
  · intro t z
    refine (norm_cirMovingFrozenVariation_le hν hr j s d hT' (m z) (θ t)).trans_eq ?_
    ring
  · obtain ⟨w,hw,_⟩ := hf.self_of_nhds
    refine ae_of_all _ fun t u => ?_
    rw [eq (g y) w hw (θ t)]
    exact cirMovingFrozenForm_shifted_garding hν hr j s d hT' w hξ ht (θ t) u
  · filter_upwards [hf] with p hp
    obtain ⟨w,hw,h⟩ := hp
    have step := Classical.choose_spec (h i k hik)
    let U := Classical.choose step
    have hu := (Classical.choose_spec step).1
    have hZ := (Classical.choose_spec step).2
    refine ⟨U,?_,hZ⟩
    exact (congrArg (RepresentsPivotAction U)
      (funext fun t => (eq (g p) w hw (θ t)).symm)).mp hu

end DufetelleMath.MathematicalFinance
