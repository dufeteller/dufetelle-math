/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianBandEquivalences
import DufetelleMath.MathematicalFinance.CIRPointwiseCovarianceJet

/-! Local light Gårding estimates at the references, without a rank-one term. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {a b ν rate r T₀ : ℝ}

local notation "B" => BoundedContinuousFunction ℝ ℝ
local notation "I" => Icc (0 : ℝ) T₀
local notation "μ[" j "]" => cirEnergyMeasure ν rate j false

section Local

variable (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
local notation "V" => (cirClosedEnergyGraph ν rate μ[j] : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ[j] 0
local notation "P[" g "]" => cirPriceCoefficientLiftWeight hν hr j false (cirBoundedPriceCoefficient j g)

/-- The reference local form on the light energy graph, on all states and with
the light vertical test score equal to zero. -/
def HasCIRLocalBaseGarding (A D C L Q : B) (κ β : ℝ) : Prop :=
  ∀ u : V, κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j false P[A] P[D] P[C] P[L] 0 P[Q] u u +
    β*‖S u‖^2

private theorem localBaseGarding_of_score (A D C L Q : B) (κ β : ℝ)
    (h : ∀ u : V, κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j false P[A] P[D] P[C] P[L]
      (cirStationaryVerticalTestScoreClass (rate := rate) hν j false) P[Q] u u + β*‖S u‖^2) :
    HasCIRLocalBaseGarding hν hr ξ j A D C L Q κ β := by
  rw [cirStationaryVerticalTestScoreClass_light_eq_zero] at h
  exact h

/-- The identical inequality with the original light lift of the coefficient classes. -/
theorem HasCIRLocalBaseGarding.light {A D C L Q : B} {κ β : ℝ}
    (h : HasCIRLocalBaseGarding hν hr ξ j A D C L Q κ β) (u : V) :
    let W := fun g : B => cirLightPriceCoefficientLift hν hr j (cirBoundedPriceCoefficient j g)
    κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j false (W A) (W D) (W C) (W L) 0 (W Q) u u +
      β*‖S u‖^2 := by
  simpa only [cirPriceCoefficientLiftWeight_light] using h u

end Local

variable {ξ : ℝ}

section Gaussian

variable (hb : 1 < b) (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)

/-- A positive threshold common to the physical inverse and the local form.
It is fixed before the choice of the derivative order. -/
noncomputable def cirCompensatedGaussianLocalBaseCap : ℝ :=
  min (cirCompensatedGaussianHigherPhysicalInverseCap hb.le hν hr hξ)
    (exists_cirCompensatedGaussianUniformGardingBudgets hb.le hν hr hξ).choose

theorem cirCompensatedGaussianLocalBaseCap_pos :
    0 < cirCompensatedGaussianLocalBaseCap hb hν hr hξ :=
  lt_min (cirCompensatedGaussianHigherPhysicalInverseCap_pos hb.le hν hr hξ)
    (exists_cirCompensatedGaussianUniformGardingBudgets hb.le hν hr hξ).choose_spec.1

theorem cirCompensatedGaussianLocalBaseCap_le :
    cirCompensatedGaussianLocalBaseCap hb hν hr hξ ≤
      cirCompensatedGaussianHigherPhysicalInverseCap hb.le hν hr hξ :=
  min_le_left _ _

/-- At the compensated reference the same positive coercivity and nonnegative
shift work at every date, for every center and every horizon. -/
theorem cirCompensatedGaussian_localBaseGarding (ha : 0 < a)
    (ha₀ : a < cirCompensatedGaussianLocalBaseCap hb hν hr hξ) :
    ∃ κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧ ∀ {T : ℝ} (j : ℝ) (_hT : 0 ≤ T)
      [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] (t : Icc (0 : ℝ) T),
      let ρ := cirGaussianCompensatedCorrelationPath (T := T) ha.le hb.le ν ξ (ν/rate)
      HasCIRLocalBaseGarding hν hr ξ j (BoundedContinuousFunction.const ℝ a)
        (cirGaussianCompensatedDriftPath ha.le hb.le t)
        (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ t)
        (cirGaussianCompensatedOperatorPriceScorePath ha.le hb.le j t)
        (cirGaussianCompensatedReactionPath ha.le hb.le t) κ β := by
  have H := exists_cirCompensatedGaussianUniformGardingBudgets hb.le hν hr hξ
  have hG : a ≤ H.choose := ha₀.le.trans (min_le_right _ _)
  obtain ⟨κ,β,hκ,hβ,h⟩ := H.choose_spec.2 ha hG
  refine ⟨κ false, β false false, hκ false, hβ false false, ?_⟩
  intro T j hT hLight t ρ
  have Hₜ := @h T j hT hLight (fun w => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j w)
  exact localBaseGarding_of_score hν hr ξ j _ _ _ _ _ _ _ (Hₜ.2 false t)

end Gaussian

section Stationary

variable (hb : 1 < b) (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (ρ : Icc (0 : ℝ) T₀ → ℝ → ℝ)

/-- Only the intrinsic first-price budget enters either threshold. -/
noncomputable def cirPointwiseStationaryLocalBaseCap : ℝ :=
  min (cirStationaryPointwiseVarianceCap hb hν hr hξ hr₀ hr₁ ρ)
    (exists_cirStationaryInitialPriceUniformGardingBudgets hb.le hν hr hξ hr₀ hr₁
      (cirStationaryPointwiseFirstPriceBudget_nonneg ρ)).choose

theorem cirPointwiseStationaryLocalBaseCap_pos :
    0 < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ :=
  lt_min (cirStationaryPointwiseVarianceCap_pos hb hν hr hξ hr₀ hr₁ ρ)
    (exists_cirStationaryInitialPriceUniformGardingBudgets hb.le hν hr hξ hr₀ hr₁
      (cirStationaryPointwiseFirstPriceBudget_nonneg ρ)).choose_spec.1

theorem cirPointwiseStationaryLocalBaseCap_le :
    cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ ≤
      cirStationaryPointwiseVarianceCap hb hν hr hξ hr₀ hr₁ ρ :=
  min_le_left _ _

/-- A single time slice in the space of bounded continuous price profiles, with no hypothesis of
continuity in time for the supremum norm. -/
noncomputable def cirLocalBaseCorrelationSlice (hρb : ∀ t x, |ρ t x| ≤ r)
    (hρ : ∀ t, ContDiff ℝ 1 (ρ t)) (t : I) : B :=
  BoundedContinuousFunction.mkOfBound ⟨ρ t,(hρ t).continuous⟩ (r+r) fun x y => by
    change dist (ρ t x) (ρ t y) ≤ _
    rw [Real.dist_eq]
    exact (abs_sub ..).trans (add_le_add (hρb t x) (hρb t y))

/-- The covariance coefficient used in the full physical equation, at a single date. -/
noncomputable def cirLocalBaseCovarianceSlice (ν rate a ξ : ℝ)
    (hρb : ∀ t x, |ρ t x| ≤ r) (hρ : ∀ t, ContDiff ℝ 1 (ρ t)) (t : I) : B :=
  (Real.sqrt a * ξ * Real.sqrt (rate/ν)) • cirLocalBaseCorrelationSlice ρ hρb hρ t

theorem cirLocalBaseCovarianceSlice_apply (ν rate a ξ : ℝ)
    (hρb : ∀ t x, |ρ t x| ≤ r) (hρ : ∀ t, ContDiff ℝ 1 (ρ t)) (t : I) (x : ℝ) :
    cirLocalBaseCovarianceSlice ρ ν rate a ξ hρb hρ t x =
      (Real.sqrt a * ξ * Real.sqrt (rate/ν)) * ρ t x := rfl

/-- The actual order-zero covariance jet has this spatial representative. -/
theorem cirLocalBaseCovarianceSlice_eq_jet (ν rate a ξ : ℝ) (ha : 0 ≤ a)
    (hT₀ : 0 ≤ T₀) (hρb : ∀ t x, |ρ t x| ≤ r) (hρ : ∀ t, ContDiff ℝ 1 (ρ t)) (t : I) (x : ℝ) :
    cirLocalBaseCovarianceSlice ρ ν rate a ξ hρb hρ t x =
      cirPointwiseCovarianceJet ν rate a ξ hT₀ ρ 0 t.val x := by
  rw [cirLocalBaseCovarianceSlice_apply,cirPointwiseCovarianceJet_zero,
    clampTimeInterval_apply_of_mem hT₀ t.property,mul_div_assoc,Real.sqrt_mul ha]
  ring

/-- Freezing the price profile at each date allows the uniform local bound to
be used directly at the pointwise reference. Only first derivatives are required. -/
theorem cirPointwiseStationary_localBaseGarding (ha : 0 < a)
    (hρb : ∀ t x, |ρ t x| ≤ r) (hρ : ∀ t, ContDiff ℝ 1 (ρ t)) {M₁ : ℝ}
    (hρx : ∀ t x, |deriv (ρ t) x| ≤ M₁)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ) :
    ∃ κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧ ∀ (j : ℝ)
      [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] (t : I),
      HasCIRLocalBaseGarding hν hr ξ j (BoundedContinuousFunction.const ℝ a)
        (cirStationaryBoundedPriceDriftPath ha.le (zero_le_one.trans hb.le) t)
        (cirLocalBaseCovarianceSlice ρ ν rate a ξ hρb hρ t)
        (cirStationaryOperatorPriceScorePath (zero_le_one.trans hb.le) j t)
        0 κ β := by
  have H := exists_cirStationaryInitialPriceUniformGardingBudgets hb.le hν hr hξ hr₀ hr₁
    (cirStationaryPointwiseFirstPriceBudget_nonneg ρ)
  have hG : a ≤ H.choose := ha₀.le.trans (min_le_right _ _)
  obtain ⟨κ,β,hκ,hβ,h⟩ := H.choose_spec.2 ha hG
  refine ⟨κ false, β false false, hκ false, hβ false false, ?_⟩
  intro j hLight t
  let c := ContinuousMap.const I (cirLocalBaseCorrelationSlice ρ hρb hρ t)
  have hd := cirStationaryPointwisePrice_add_deriv_le_firstPriceBudget ρ hρb hρx t
  have Hₜ := @h T₀ j (t.property.1.trans t.property.2) hLight
    (fun w => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j w) c
    (fun _ => hρ t) (fun _ => hρb t) (fun _ => hd)
  exact localBaseGarding_of_score hν hr ξ j _ _ _ _ _ _ _ (Hₜ.2 false t)

/-- Application with the price derivatives in §19.1. At each date the covariance
representative is specified by the same clamped jet as in the source equation.
The higher-order bound is used only to justify that the first-order supremum is finite. -/
theorem cirPointwiseStationary_localBaseGarding_of_priceDerivatives
    (ha : 0 < a) (hT₀ : 0 ≤ T₀) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) {M : ℝ}
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    ∃ κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧ ∀ t : I, ∃ c : B,
      (∀ x, c x = cirPointwiseCovarianceJet ν rate a ξ hT₀ ρ 0 t.val x) ∧
      ∀ (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)],
      HasCIRLocalBaseGarding hν hr ξ j (BoundedContinuousFunction.const ℝ a)
        (cirStationaryBoundedPriceDriftPath ha.le (zero_le_one.trans hb.le) t) c
        (cirStationaryOperatorPriceScorePath (zero_le_one.trans hb.le) j t)
        0 κ β := by
  have hc (t : I) : ContDiff ℝ 1 (ρ t) := by
    change ContDiff ℝ (↑(1 : ℕ)) (ρ t)
    refine contDiff_nat_iff_iteratedDeriv.mpr ⟨?_,?_⟩
    · exact fun k hk => (hρ k (by omega) t).continuous
    · exact fun k hk => hρ k (by omega) t
  have hd (t : I) (x : ℝ) : |deriv (ρ t) x| ≤ M := by
    simpa only [iteratedDeriv_one,Real.norm_eq_abs] using hρB 1 (by omega) t x
  obtain ⟨κ,β,hκ,hβ,h⟩ :=
    cirPointwiseStationary_localBaseGarding hb hν hr hξ hr₀ hr₁ ρ ha hρb hc hd ha₀
  refine ⟨κ,β,hκ,hβ,fun t => ⟨cirLocalBaseCovarianceSlice ρ ν rate a ξ hρb hc t,?_,?_⟩⟩
  · exact cirLocalBaseCovarianceSlice_eq_jet ρ ν rate a ξ ha.le hT₀ hρb hc t
  · intro j _
    exact h j t

end Stationary

end DufetelleMath.MathematicalFinance
