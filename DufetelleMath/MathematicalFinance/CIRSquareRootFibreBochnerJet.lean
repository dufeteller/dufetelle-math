/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSquareRootFibreHorizontal
import DufetelleMath.MathematicalFinance.CIRSquareRootFibrePriceBand

/-! Simultaneous weak price derivatives through the extra horizontal order in Bochner time. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirSqrtFibrePriceGraphGroup cirSqrtFibrePriceGraphSpace

variable {α : Type*} [MeasurableSpace α] (τ : Measure α)
  {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "ω" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "W" => (Lp H 2 ω : Type)
local notation "S" => cirProductPivotSections hν hr j heavy
local notation "L" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "c" => Real.sqrt (ν/rate)
local notation "ν₀" => zero_lt_one.trans hν
local notation "A" => cirPriceValueTest ν₀ hr j heavy
local notation "D" => cirPriceWeakDerivativeTest ν₀ hr j heavy
local notation "K" => max (Real.sqrt (2*(if heavy then ν+1 else ν)/rate + 4/rate^2)) c

/-- All spatial price tests can be imposed simultaneously at almost every date.
The horizontal flux thus gives the entire next square-root state in the pivot. -/
theorem cirSquareRootFibre_eq_horizontal_ae (u v : Lp V 2 τ)
    (h : ∀ φ : cirInteriorTests, (A φ).compLpL 2 τ v = (D φ).compLpL 2 τ u) :
    ∀ᵐ t ∂τ, L (v t) = c • X (u t) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology V := inferInstanceAs (SecondCountableTopology ↥(cirClosedEnergyGraph ν rate μ))
  let C (φ : cirInteriorTests) : Set (V × V) := {z | A φ z.2 = D φ z.1}
  have hClosed (φ : cirInteriorTests) : IsClosed (C φ) :=
    isClosed_eq ((A φ).continuous.comp continuous_snd) ((D φ).continuous.comp continuous_fst)
  have he (φ : cirInteriorTests) : ∀ᵐ t ∂τ, (u t,v t) ∈ C φ := by
    filter_upwards [(A φ).coeFn_compLpL v,(D φ).coeFn_compLpL u] with t hv hu
    exact hv.symm.trans ((congrArg (fun z : Lp ℝ 2 τ => z t) (h φ)).trans hu)
  exact (ae_forall_mem_of_isClosed (fun t => (u t,v t)) C hClosed he).mono fun t ht =>
    cirSquareRootFibre_eq_horizontal_of_weakTests hν hr j heavy (u t) (v t) ht

local notation "F" => (S).toContinuousLinearMap.comp L
local notation "G" => (S).toContinuousLinearMap.comp (c • X)

/-- The extra price order is provided by the horizontal component at the last available
energy order. All lower coordinates are the actual square-root observations. -/
noncomputable def cirSquareRootFibreBochnerJet (s : ℕ) (u : Fin (s+1) → Lp V 2 τ) :
    Fin (s+2) → Lp W 2 τ :=
  Fin.lastCases ((G).compLpL 2 τ (u (Fin.last s))) (fun k => (F).compLpL 2 τ (u k))

local notation "J" => cirSquareRootFibreBochnerJet τ hν hr j heavy

theorem cirSquareRootFibreBochnerJet_castSucc (s : ℕ) (u : Fin (s+1) → Lp V 2 τ)
    (k : Fin (s+1)) : J s u k.castSucc = (F).compLpL 2 τ (u k) :=
  Fin.lastCases_castSucc (motive := fun _ => Lp W 2 τ)
    (last := (G).compLpL 2 τ (u (Fin.last s))) (cast := fun i => (F).compLpL 2 τ (u i)) k

theorem cirSquareRootFibreBochnerJet_last (s : ℕ) (u : Fin (s+1) → Lp V 2 τ) :
    J s u (Fin.last (s+1)) = (G).compLpL 2 τ (u (Fin.last s)) :=
  Fin.lastCases_last (motive := fun _ => Lp W 2 τ)
    (last := (G).compLpL 2 τ (u (Fin.last s))) (cast := fun i => (F).compLpL 2 τ (u i))

/-- Both coordinates of every consecutive pair in the fibre jet are the two
observations of one energy state, on a single full-measure set of dates. -/
theorem cirSquareRootFibreBochnerJet_ae (s : ℕ) (u : Fin (s+1) → Lp V 2 τ)
    (h : ∀ (i : Fin s) (φ : cirInteriorTests),
      (A φ).compLpL 2 τ (u i.succ) = (D φ).compLpL 2 τ (u i.castSucc)) :
    ∀ᵐ t ∂τ, ∀ k : Fin (s+1),
      J s u k.castSucc t = S (L (u k t)) ∧ J s u k.succ t = S (c • X (u k t)) := by
  have hlow (k : Fin (s+1)) : ∀ᵐ t ∂τ, J s u k.castSucc t = S (L (u k t)) := by
    rw [cirSquareRootFibreBochnerJet_castSucc]
    exact (F).coeFn_compLpL (u k)
  have htop : ∀ᵐ t ∂τ, J s u (Fin.last (s+1)) t = S (c • X (u (Fin.last s) t)) := by
    rw [cirSquareRootFibreBochnerJet_last]
    exact (G).coeFn_compLpL (u (Fin.last s))
  have hpair (i : Fin s) := cirSquareRootFibre_eq_horizontal_ae τ hν hr j heavy
    (u i.castSucc) (u i.succ) (h i)
  filter_upwards [ae_all_iff.2 hlow,htop,ae_all_iff.2 hpair] with t ht ht' hp
  intro k
  refine ⟨ht k,?_⟩
  induction k using Fin.lastCases with
  | last => exact ht'
  | cast i => exact (ht i.succ).trans (congrArg S (hp i))

/-- Every weak price derivative through order s+1, tested simultaneously in all
fibre directions and against all smooth compactly supported price tests. -/
theorem cirSquareRootFibreBochnerJet_weakTests (s : ℕ) (u : Fin (s+1) → Lp V 2 τ)
    (h : ∀ (i : Fin s) (φ : cirInteriorTests),
      (A φ).compLpL 2 τ (u i.succ) = (D φ).compLpL 2 τ (u i.castSucc)) :
    ∀ᵐ t ∂τ, ∀ (k : Fin (s+1)) (a : H) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,J s u k.succ t x⟫_ℝ*φ x) = -(∫ x, ⟪a,J s u k.castSucc t x⟫_ℝ*deriv φ x) := by
  filter_upwards [cirSquareRootFibreBochnerJet_ae τ hν hr j heavy s u h] with t ht
  intro k a φ hφ hφC
  rw [(ht k).1,(ht k).2]
  exact cirSquareRootFibreHorizontal_weakTest hν hr j heavy (u k t) a φ hφ hφC

/-- The extra horizontal derivative and all the lower orders share the same
operator budget, independent of the order, the center and the time measure. -/
theorem norm_cirSquareRootFibreBochnerJet_le (s : ℕ) (u : Fin (s+1) → Lp V 2 τ)
    {B : ℝ} (hB : ∀ i, ‖u i‖ ≤ B) (k : Fin (s+2)) :
    ‖J s u k‖ ≤ K*B := by
  let E := cirSquareRootFibrePriceGraphMap hν hr j heavy
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have he (v : V) : max ‖F v‖ ‖G v‖ ≤ K*‖v‖ :=
    (E.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (norm_cirSquareRootFibrePriceGraphMap_le hν hr j heavy) (norm_nonneg v))
  have h (A' : V →L[ℝ] W) (hA : ∀ v, ‖A' v‖ ≤ K*‖v‖) (i : Fin (s+1)) :
      ‖A'.compLpL 2 τ (u i)‖ ≤ K*B :=
    ((A'.compLpL 2 τ).le_opNorm _).trans (mul_le_mul
      (A'.norm_compLpL_le.trans (ContinuousLinearMap.opNorm_le_bound _ hK hA)) (hB i)
      (norm_nonneg _) hK)
  induction k using Fin.lastCases with
  | last =>
    rw [cirSquareRootFibreBochnerJet_last]
    exact h G (fun v => (le_max_right _ _).trans (he v)) (Fin.last s)
  | cast i =>
    rw [cirSquareRootFibreBochnerJet_castSucc]
    exact h F (fun v => (le_max_left _ _).trans (he v)) i

end DufetelleMath.MathematicalFinance
