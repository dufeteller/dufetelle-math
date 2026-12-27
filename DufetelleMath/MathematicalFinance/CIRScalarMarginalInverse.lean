/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantMarginalGraph
import Foundations.Analysis.WeightedScalarPriceForm
import Foundations.Analysis.BoundedFormClassGardingInverse
import Foundations.Analysis.BoundedBochnerTimePath
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The scalar marginal inverse on the factor-constant CIR energy graph. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6250000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirScalarMarginalGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirScalarMarginalGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K" => cirConstantMarginalGraph hν hr j false
local notation "G" => (cirConstantMarginalGraph hν hr j false : Type)
local notation "H" => (Lp ℝ 2 w : Type)
local notation "B" => (Lp ℝ ⊤ w : Type)
local notation "Y" => (G →L[ℝ] ℝ)
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "S" => (cirClosedEnergyMarginal hν hr j false).comp (K).subtypeL
local notation "D" => (cirClosedEnergyMarginalDerivative hν hr j false).comp (K).subtypeL

noncomputable local instance cirScalarMarginalFixedGroup : NormedAddCommGroup G :=
  (K).normedAddCommGroup

noncomputable local instance cirScalarMarginalFixedSpace : NormedSpace ℝ G :=
  (K).normedSpace

/-- The fixed physical marginal mass in the scalar price pivot. -/
noncomputable def cirScalarMarginalMass : G →L[ℝ] Y :=
  let Z : G →L[ℝ] H := S
  (((ContinuousLinearMap.compL ℝ G H ℝ).flip Z).comp (innerSL ℝ)).comp Z

local notation "J" => cirScalarMarginalMass hν hr j

@[simp]
theorem cirScalarMarginalMass_apply (u v : G) : J u v = inner ℝ (S u) (S v) := rfl

/-- On the factor-constant subspace the scalar pivot is injective. -/
theorem cirConstantMarginalGraph_marginal_injective : Function.Injective (S : G → H) := by
  intro u v e
  have he : cirClosedEnergyMarginal hν hr j false (u-v).val = 0 := by
    change (cirClosedEnergyMarginal hν hr j false) (u.val-v.val) = 0
    exact (map_sub _ _ _).trans (sub_eq_zero.mpr e)
  have hz := cirClosedConstantMeanLift_eq_zero hν hr j false _ he
  rw [(mem_cirConstantMarginalGraph_iff hν hr j false _).mp (u-v).property] at hz
  exact sub_eq_zero.mp (Subtype.ext hz)

noncomputable local instance cirScalarMarginalFormGroup : NormedAddCommGroup (G →L[ℝ] Y) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- The four collected scalar price coefficients define a continuous
spatial form on the factor-constant energy graph. -/
noncomputable def cirScalarMarginalSpatialPath
    (coeff : C(Icc (0 : ℝ) T,B × B × B × B)) : C(Icc (0 : ℝ) T,G →L[ℝ] Y) :=
  let F : (B × B × B × B) →L[ℝ] G →L[ℝ] Y := weightedScalarPriceCoefficientMap S D
  ⟨fun t => F (coeff t),F.continuous.comp coeff.continuous⟩

/-- The zero-trace scalar evolution operator on its bounded form class. -/
noncomputable def cirScalarMarginalEvolution (hT : 0 ≤ T)
    (coeff : C(Icc (0 : ℝ) T,B × B × B × B)) :
    zeroTraceTimeGraph (μ := τ) J 0 →L[ℝ] Lp Y 2 τ :=
  let A := cirScalarMarginalSpatialPath hν hr j coeff
  @zeroTraceEvolutionOfClass G (K).normedAddCommGroup (K).normedSpace T J (boundedBochnerTimePath hT A)

/-- Inverting the weighted scalar price equation gives the zero-trace
marginal response with a quantitative Gårding bound. -/
theorem exists_cirScalarMarginalClassEquiv (hT : 0 ≤ T)
    (coeff : C(Icc (0 : ℝ) T,B × B × B × B)) {m b q : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hprincipal : ∀ t, ∀ᵐ x ∂w, m ≤ (coeff t).1 x)
    (hcross : ∀ t, ‖(coeff t).2.1‖+‖(coeff t).2.2.1‖ ≤ b)
    (hreaction : ∀ t, ‖(coeff t).2.2.2‖ ≤ q) :
    let A := cirScalarMarginalSpatialPath hν hr j coeff
    let k := m+b^2/m+2*q
    ∃ E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] Lp Y 2 τ,
      E.toContinuousLinearMap = cirScalarMarginalEvolution hν hr j hT coeff ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp (k*T)/(m/2)) (1+‖A‖*Real.exp (k*T)/(m/2))*‖F‖ := by
  intro A k
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μe) := inferInstance
  let N : NormedAddCommGroup G := (K).normedAddCommGroup
  let I : @InnerProductSpace ℝ G _ N.toSeminormedAddCommGroup := inferInstance
  let C : CompleteSpace G := completeSpace_cirConstantMarginalGraph hν hr j false
  let Z : SeparableSpace G := inferInstanceAs (SeparableSpace (cirConstantMarginalGraph hν hr j false))
  have hJ (u : G) (hu : u ≠ 0) : 0 < J u u := by
    rw [cirScalarMarginalMass_apply,real_inner_self_eq_norm_sq]
    refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h => hu ?_)
    apply cirConstantMarginalGraph_marginal_injective hν hr j
    rw [h,map_zero]
  have hSym : ∀ u v : G, J u v = J v u := by
    intro u v
    rw [cirScalarMarginalMass_apply,cirScalarMarginalMass_apply]
    exact real_inner_comm _ _
  have hK : 0 ≤ k := by dsimp only [k]; positivity
  have hG (t : Icc (0 : ℝ) T) (u : G) : m/2*‖u‖^2 ≤ A t u u+k/2*J u u := by
    have hu (x : G) : ‖x‖^2 ≤ ‖S x‖^2+‖D x‖^2 := (cirConstantMarginalGraph_light_norm_sq hν hr j x).le
    have h := weightedScalarPriceForm_garding S D (coeff t).1 (coeff t).2.1 (coeff t).2.2.1
      (coeff t).2.2.2 hm (hprincipal t) hu u
    have hnorm : (‖(coeff t).2.1‖+‖(coeff t).2.2.1‖)^2 ≤ b^2 :=
      pow_le_pow_left₀ (by positivity) (hcross t) 2
    have hBudget : m/2+(‖(coeff t).2.1‖+‖(coeff t).2.2.1‖)^2/(2*m)+‖(coeff t).2.2.2‖ ≤ k/2 := by
      have hb₀ := div_le_div_of_nonneg_right hnorm (show 0 ≤ 2*m by positivity)
      have e : k/2 = m/2+b^2/(2*m)+q := by dsimp only [k]; ring
      rw [e]
      exact add_le_add (add_le_add le_rfl hb₀) (hreaction t)
    have hA : A t = weightedScalarPriceForm S D (coeff t).1 (coeff t).2.1 (coeff t).2.2.1 (coeff t).2.2.2 :=
      weightedScalarPriceCoefficientMap_apply S D _ _ _ _
    rw [cirScalarMarginalMass_apply,real_inner_self_eq_norm_sq,hA]
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hBudget (sq_nonneg ‖S u‖)))
  exact @exists_zeroTraceEvolutionClassEquiv_of_continuous_garding G N I C Z T hT J hJ hSym A
    (boundedBochnerTimePath hT A) (boundedBochnerTimePath_ae hT A) (m/2) k (by positivity) hK hG

end DufetelleMath.MathematicalFinance
