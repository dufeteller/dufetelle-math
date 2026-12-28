/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantStateNorm
import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyFamily
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms
import DufetelleMath.MathematicalFinance.CIRJointBochnerFluxWeakTests
import DufetelleMath.MathematicalFinance.CIRBochnerPriceDerivative

/-! The reference density as a compatible physical time-energy jet for gamma moments. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformEnergyMapGraphGroup cirUniformEnergyMapGraphSpace

private theorem exists_constantMomentGraph {T T₀ : ℝ} (hT : 0 ≤ T) (hle : T ≤ T₀)
    {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (S : V →L[ℝ] H) (hS : ‖S‖ ≤ 1) (v : V) :
    ∃ u : timeContinuousImageGraph hT S,
      ‖u‖ ≤ max 1 (Real.sqrt T₀)*‖v‖ ∧
      (∀ t, u.val.1 t = S v) ∧ (∀ᵐ t ∂volume.restrict (Ioc 0 T), u.val.2 t = v) := by
  let f := ContinuousMap.const (Icc (0 : ℝ) T) (S v)
  let g := ContinuousMap.const (Icc (0 : ℝ) T) v
  let w := clampedContinuousTimeToLp hT g
  have hw : ∀ᵐ t ∂volume.restrict (Ioc 0 T), w t = v := clampedContinuousTimeToLp_ae hT g
  have hmem : (f,w) ∈ timeContinuousImageGraph hT S :=
    (mem_timeContinuousImageGraph_iff hT S f w).mpr (hw.mono fun _ ht => congrArg S ht.symm)
  refine ⟨⟨(f,w),hmem⟩,?_,fun _ => rfl,hw⟩
  have hf : ‖f‖ ≤ 1*‖v‖ :=
    (ContinuousMap.norm_le _ (by positivity : 0 ≤ 1*‖v‖)).mpr fun _ => S.le_of_opNorm_le hS v
  have hg : ‖g‖ ≤ ‖v‖ := (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun _ => le_rfl
  change max ‖f‖ ‖w‖ ≤ _
  exact max_le (hf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)))
    ((norm_clampedContinuousTimeToLp_le hT g).trans
      (mul_le_mul ((Real.sqrt_le_sqrt hle).trans (le_max_right _ _)) hg (norm_nonneg _)
        (zero_le_one.trans (le_max_left _ _))))

private theorem extends_constantMomentGraph {T : ℝ} (hT : 0 ≤ T)
    {V H I : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (S : V →L[ℝ] H) (s : ℕ)
    (A D : I → V →L[ℝ] ℝ) (v : timeContinuousImageGraph hT S)
    (hD : ∀ i, (D i).compLpL 2 (volume.restrict (Ioc 0 T)) v.val.2 = 0) :
    ∃ u : Fin (s+1) → timeContinuousImageGraph hT S, u 0 = v ∧
      (∀ k, ‖u k‖ ≤ ‖v‖) ∧ ∀ (i : Fin s) (φ : I),
        (A φ).compLpL 2 (volume.restrict (Ioc 0 T)) (u i.succ).val.2 =
          (D φ).compLpL 2 (volume.restrict (Ioc 0 T)) (u i.castSucc).val.2 := by
  let u := fun k : Fin (s+1) => if k = 0 then v else 0
  refine ⟨u,ite_eq_left rfl,?_,?_⟩
  · intro k
    unfold u
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  · intro i φ
    have hs : (u i.succ).val.2 = 0 := by
      unfold u
      rw [ite_eq_right (Fin.succ_ne_zero i)]
      rfl
    rw [hs,map_zero]
    by_cases h : i.castSucc = 0
    · have h₀ : u i.castSucc = v := ite_eq_left h
      rw [h₀]; exact (hD φ).symm
    · have hz : (u i.castSucc).val.2 = 0 := by
        unfold u
        rw [ite_eq_right h]
        rfl
      rw [hz,map_zero]

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T) (heavy : Bool)

local notation "ν₀" => zero_lt_one.trans hν
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "K[" t "]" =>
  max 1 (Real.sqrt t) * Real.sqrt ((cirEnergyMeasure ν rate 0 heavy).real univ)

section

variable (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "V" => (cirClosedEnergyGraph ν rate μ[j] : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ[j] 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ[j] 1
local notation "D" => cirPriceWeakDerivativeTest ν₀ hr j heavy

private theorem cirPriceWeakDerivativeTest_zero_of_horizontal (v : V)
    (hx : X v = 0) (φ : cirInteriorTests) : D φ v = 0 := by
  change cirFluxNegativePriceTest hν hr j heavy φ (S v) = 0
  rw [cirFluxNegativePriceTest_apply,
    ← (cirClosedEnergyGraph_price_factor_weak_pairings ν₀ hr j heavy φ v).1, hx]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 (μ[j])] with z hz
  rw [hz,Pi.zero_apply,zero_mul]

private theorem exists_cirConstantMomentBand (hle : T ≤ T₀) :
    ∃ u : timeContinuousImageGraph hT.le S, ‖u‖ ≤ K[T₀] ∧
      (∀ φ : cirInteriorTests, (D φ).compLpL 2 τ u.val.2 = 0) ∧
      ∀ t : Θ, ∀ᵐ z ∂μ[j], u.val.1 t z = 1 := by
  refine (exists_cirClosedEnergyGraph_reference_norm hν hr j heavy).elim fun v hv => ?_
  refine (exists_constantMomentGraph hT.le hle S
    (norm_cirClosedEnergyGraph_component_op_le 0) v).elim fun u hu => ?_
  refine ⟨u,hu.1.trans_eq (congrArg (max 1 (Real.sqrt T₀) * ·) hv.2.2.2),?_,fun t => ?_⟩
  · intro φ
    apply Lp.ext
    filter_upwards [(D φ).coeFn_compLpL u.val.2,hu.2.2,Lp.coeFn_zero ℝ 2 τ] with t hd ht' hz
    exact hd.trans ((congrArg (D φ) ht').trans
      ((cirPriceWeakDerivativeTest_zero_of_horizontal hν hr heavy j v hv.2.1 φ).trans hz.symm))
  · exact (hu.2.1 t).symm ▸ hv.1

private theorem exists_cirConstantMomentJetBand (s : ℕ) (hle : T ≤ T₀) :
    ∃ u : Fin (s+1) → timeContinuousImageGraph hT.le S,
      (∀ k, ‖u k‖ ≤ K[T₀]) ∧ (∀ (i : Fin s) (φ : cirInteriorTests),
        (cirPriceValueTest ν₀ hr j heavy φ).compLpL 2 τ (u i.succ).val.2 =
          (D φ).compLpL 2 τ (u i.castSucc).val.2) ∧
      ∀ t : Θ, ∀ᵐ z ∂μ[j], (u 0).val.1 t z = 1 := by
  refine (exists_cirConstantMomentBand hν hr hT heavy j hle).elim fun v hv => ?_
  refine (extends_constantMomentGraph hT.le S s (cirPriceValueTest ν₀ hr j heavy) D v hv.2.1).elim
    fun u hu => ⟨u,fun k => (hu.2.1 k).trans hv.1,hu.2.2,?_⟩
  exact hu.1.symm ▸ hv.2.2

end

variable [localFinite : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "S[" j "]" => @cirClosedEnergyGraph_component ν rate μ[j] (localFinite j) 0
local notation "G[" j "]" => timeContinuousImageGraph hT.le S[j]

/-- The order-zero state is one and all higher orders are zero. The same
explicit bound works for every price center and every horizon up to T₀. -/
theorem exists_cirConstantMomentTimeJet_le (s : ℕ) (hle : T ≤ T₀) :
    ∃ u : ∀ j : ℤ, Fin (s+1) → G[j],
      (∀ j k, ‖u j k‖ ≤ K[T₀]) ∧
      (∀ (j : ℤ) (i : Fin s) (test : cirInteriorTests),
        (cirPriceValueTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.succ).val.2 =
          (cirPriceWeakDerivativeTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.castSucc).val.2) ∧
      (∀ (j k : ℤ) (t : Θ),
        cirEnergyPivot_changeCenter ν₀ hr heavy j k ((u j 0).val.1 t) = (u k 0).val.1 t) ∧
      ∀ (j : ℤ) (t : Θ), ∀ᵐ z ∂μ[j], (u j 0).val.1 t z = 1 := by
  have hl := fun j : ℤ =>
    @exists_cirConstantMomentJetBand ν rate T T₀ hν hr hT heavy (j : ℝ) (localFinite j) s hle
  let u := fun j => (hl j).choose
  have h₁ (j : ℤ) := (hl j).choose_spec.2.2
  refine ⟨u,fun j => (hl j).choose_spec.1,fun j => (hl j).choose_spec.2.1,?_,h₁⟩
  intro j k t
  have hc := cirEnergyMeasure_center_le ν₀ hr (j : ℝ) (k : ℝ) heavy
  apply Lp.ext
  refine (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hc ((u j 0).val.1 t)).trans ?_
  filter_upwards [(Measure.absolutelyContinuous_of_le_smul hc).ae_le (h₁ j t),h₁ k t]
    with z hj hk
  exact hj.trans hk.symm

/-- The compatible reference jet required by the marked moment construction. -/
theorem exists_cirConstantMomentTimeJet (s : ℕ) :
    ∃ (B : ℝ) (u : ∀ j : ℤ, Fin (s+1) → G[j]), 0 ≤ B ∧
      (∀ j k, ‖u j k‖ ≤ B) ∧
      (∀ (j : ℤ) (i : Fin s) (test : cirInteriorTests),
        (cirPriceValueTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.succ).val.2 =
          (cirPriceWeakDerivativeTest ν₀ hr (j : ℝ) heavy test).compLpL 2 τ (u j i.castSucc).val.2) ∧
      (∀ (j k : ℤ) (t : Θ),
        cirEnergyPivot_changeCenter ν₀ hr heavy j k ((u j 0).val.1 t) = (u k 0).val.1 t) ∧
      ∀ (j : ℤ) (t : Θ), ∀ᵐ z ∂μ[j], (u j 0).val.1 t z = 1 := by
  exact (exists_cirConstantMomentTimeJet_le hν hr hT heavy s (le_refl T)).elim fun u hu =>
    ⟨K[T],u,by positivity,hu⟩

end DufetelleMath.MathematicalFinance
