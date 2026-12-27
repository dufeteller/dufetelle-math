/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantMeanOrthogonality
import Foundations.Analysis.BoundedSectionSplit
import DufetelleMath.MathematicalFinance.CIRNormalizedGammaMoments

/-! The closed factor-constant marginal graph and its bounded section. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirMarginalSpatialGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMarginalSpatialGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "P" => cirClosedConstantMeanLift hν hr j heavy
local notation "M" => cirClosedEnergyMarginal hν hr j heavy
local notation "S" => cirClosedEnergyGraph_component ν rate μe

/-- Fixed states of the original-gamma constant lift form a closed spatial graph. -/
noncomputable def cirConstantMarginalGraph : Submodule ℝ V :=
  (ContinuousLinearMap.id ℝ V-P).ker

local notation "K" => cirConstantMarginalGraph hν hr j heavy

theorem mem_cirConstantMarginalGraph_iff (u : V) : u ∈ K ↔ P u = u := by
  change u-P u = 0 ↔ P u = u
  rw [sub_eq_zero,eq_comm]

theorem isClosed_cirConstantMarginalGraph : IsClosed (K : Set V) :=
  ContinuousLinearMap.isClosed_ker _

theorem completeSpace_cirConstantMarginalGraph : CompleteSpace K := by
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  exact (isClosed_cirConstantMarginalGraph hν hr j heavy).completeSpace_coe

theorem cirClosedConstantMeanLift_idempotent (u : V) : P (P u) = P u := by
  suffices hh : P (P u-u) = 0 by rwa [map_sub,sub_eq_zero] at hh
  apply cirClosedConstantMeanLift_eq_zero hν hr j heavy
  rw [map_sub,cirClosedConstantMeanLift_marginal,sub_self]

theorem cirClosedConstantMeanLift_mem_constantMarginalGraph (u : V) : P u ∈ K :=
  (mem_cirConstantMarginalGraph_iff hν hr j heavy _).mpr (cirClosedConstantMeanLift_idempotent hν hr j heavy u)

/-- The marginal projection into the factor-constant graph. -/
noncomputable def cirConstantMarginalProjection : V →L[ℝ] K :=
  (P).codRestrict _ (cirClosedConstantMeanLift_mem_constantMarginalGraph hν hr j heavy)

local notation "Q" => cirConstantMarginalProjection hν hr j heavy

theorem cirConstantMarginalProjection_section :
    (Q).comp (K).subtypeL = ContinuousLinearMap.id ℝ K := by
  ext1 u
  apply Subtype.ext
  exact (mem_cirConstantMarginalGraph_iff hν hr j heavy _).mp u.property

theorem cirConstantMarginalProjection_apply_eq_zero_iff (u : V) :
    Q u = 0 ↔ M u = 0 := by
  constructor
  · intro h
    have e : P u = 0 := congrArg Subtype.val h
    simpa only [e,map_zero] using (cirClosedConstantMeanLift_marginal hν hr j heavy u).symm
  · intro h
    apply Subtype.ext
    exact cirClosedConstantMeanLift_eq_zero hν hr j heavy u h

/-- Bounded decomposition of an energy state into its factor-constant
marginal and its zero-original-gamma-marginal part. -/
noncomputable def cirClosedEnergyGraph_marginalSplit : V ≃L[ℝ] K × (Q).ker :=
  boundedSectionSplit Q (K).subtypeL (cirConstantMarginalProjection_section hν hr j heavy)

theorem cirConstantMarginalGraph_state_injective :
    Function.Injective ((S 0).comp (K).subtypeL) := by
  intro u v huv
  exact Subtype.ext (cirClosedEnergyGraph_state_injective hν hr j heavy huv)

/-- The factor-constant graph has its explicit lifted price jet. -/
theorem cirConstantMarginalGraph_component_ae (u : K) (i : Fin 3) :
    S i u.val =ᵐ[μe] fun z => cirConstantPriceJet ν rate
      (M u.val) (cirClosedEnergyMarginalDerivative hν hr j heavy u.val) z i := by
  have he := (mem_cirConstantMarginalGraph_iff hν hr j heavy _).mp u.property
  have hu := cirClosedConstantMeanLift_ae hν hr j heavy u.val
  rw [he] at hu
  let C := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  filter_upwards [C.coeFn_compLpL u.val.val,hu] with z hs hz
  change (C.compLpL 2 μe u.val.val) z = _
  rw [hs,hz]
  rfl

/-- A state in the constant marginal graph has zero factor derivative. -/
theorem cirConstantMarginalGraph_factorGradient_zero (u : K) : S 2 u.val = 0 := by
  apply Lp.ext
  filter_upwards [cirConstantMarginalGraph_component_ae hν hr j heavy u 2,Lp.coeFn_zero ℝ 2 μe]
    with z hz h0
  rw [hz,h0]
  rfl

private theorem lp_norm_sq_eq_integral {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace X] {m : Measure X} (v : Lp E 2 m) :
    ‖v‖^2 = ∫ z, ‖v z‖^2 ∂m := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] in
/-- At the lighter factor weight the constant marginal graph has exactly
the scalar price mass plus the scalar price derivative energy. -/
theorem cirConstantMarginalGraph_light_norm_sq
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (u : cirConstantMarginalGraph hν hr j false) :
    ‖u‖^2 = ‖cirClosedEnergyMarginal hν hr j false u.val‖^2 +
      ‖cirClosedEnergyMarginalDerivative hν hr j false u.val‖^2 := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let μ := cirEnergyMeasure ν rate j false
  let m (y : ℝ) := rate*y/ν
  let f := cirClosedEnergyMarginal hν hr j false u.val
  let g := cirClosedEnergyMarginalDerivative hν hr j false u.val
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  have hμ : μ = w.prod γ := by
    change w.prod (γ.withDensity _) = _
    simp
  have hP := (mem_cirConstantMarginalGraph_iff hν hr j false _).mp u.property
  have hw := cirClosedConstantMeanLift_ae hν hr j false u.val
  rw [hP] at hw
  have hm (y : ℝ) : m y = y/(ν/rate) := by
    dsimp only [m]
    field_simp
  have hγ : ∀ᵐ y ∂γ, 0 ≤ m y :=
    (ae_nonneg_gammaMeasure ν rate).mono fun _ hy => div_nonneg (mul_nonneg hr.le hy) (lt_trans zero_lt_one hν).le
  have hγ' : ∀ᵐ z ∂w.prod γ, 0 ≤ m z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := w) (ν := γ)).ae hγ
  have hI₀ : Integrable (fun z : ℝ × ℝ => (f z.1)^2 * (1 : ℝ)) (w.prod γ) :=
    (Lp.memLp f).integrable_sq.mul_prod (integrable_const 1)
  have iM : Integrable m γ := by
    have H := (cirGammaNormalizedWeight_moments hν hr).1.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    change Integrable (fun y => m y) γ
    simp_rw [hm]
    exact H
  have hI₁ : Integrable (fun z : ℝ × ℝ => (g z.1)^2 * m z.2) (w.prod γ) :=
    (Lp.memLp g).integrable_sq.mul_prod iM
  have hM : (∫ y, m y ∂γ) = 1 := by
    simpa only [hm] using (cirGammaNormalizedWeight_moments hν hr).2.1
  change ‖u.val.val‖^2 = ‖f‖^2+‖g‖^2
  rw [lp_norm_sq_eq_integral,lp_norm_sq_eq_integral f,lp_norm_sq_eq_integral g]
  have hwμ : ∀ᵐ z ∂μ, u.val.val z = cirConstantPriceJet ν rate f g z := hw
  have hw' : ∀ᵐ z ∂w.prod γ, u.val.val z = cirConstantPriceJet ν rate f g z :=
    Eq.mp (congrArg (fun measure => ∀ᵐ z ∂measure, u.val.val z = cirConstantPriceJet ν rate f g z) hμ) hwμ
  calc
    _ = ∫ z, ‖u.val.val z‖^2 ∂w.prod γ :=
      congrArg (fun measure => ∫ z, ‖u.val.val z‖^2 ∂measure) hμ
    _ = ∫ z : ℝ × ℝ, (f z.1)^2*(1 : ℝ)+(g z.1)^2*m z.2 ∂(w.prod γ) := by
      apply integral_congr_ae
      filter_upwards [hw',hγ'] with z hz hpos
      rw [hz,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
      change ‖f z.1‖^2+‖Real.sqrt (m z.2)*g z.1‖^2+‖(0 : ℝ)‖^2 = _
      simp only [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hpos,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),
        add_zero,mul_one]
      ring
    _ = _ := by
      rw [integral_add hI₀ hI₁,
        integral_prod_mul (fun x => (f x)^2) (fun _ : ℝ => (1 : ℝ)),
        integral_prod_mul (fun x => (g x)^2) m,hM]
      simp only [integral_const,probReal_univ,smul_eq_mul,mul_one,Real.norm_eq_abs,sq_abs]
      rfl

end DufetelleMath.MathematicalFinance
