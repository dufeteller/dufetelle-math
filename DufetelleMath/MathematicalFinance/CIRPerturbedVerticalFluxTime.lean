/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalFluxHardy
import Foundations.Analysis.BochnerOperatorFamilyJetNorm

/-! Uniform time bounds for the perturbed vertical current. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirVerticalFluxTimeGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirVerticalFluxTimeSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "M" => cirPerturbedVerticalFluxHardy_bilinear hν hr j heavy

/-- The factor-Hardy constant in the perturbed vertical current estimate. -/
noncomputable def cirPerturbedVerticalFluxConstant (ν rate : ℝ) : ℝ :=
  (1/2 : ℝ)+Real.sqrt (2*rate/(ν-1)+4/(ν-1)^2)*(ν/2+2)+
    Real.sqrt (2*(ν+1)/rate+4/rate^2)*(rate/2+1)

/-- The coefficient-to-current map has a budget independent of the localization
center and of the choice of stationary factor weight. -/
theorem norm_cirPerturbedVerticalFluxHardy_bilinear_le :
    ‖M‖ ≤ cirPerturbedVerticalFluxConstant ν rate := by
  let K := Real.sqrt (2*rate/(ν-1)+4/(ν-1)^2)
  let L := Real.sqrt (2*(ν+1)/rate+4/rate^2)
  have hν₀ : 0 ≤ ν := zero_le_one.trans hν.le
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold cirPerturbedVerticalFluxConstant; positivity) ?_
  rintro ⟨q,d,e⟩
  let C := ‖((q,d,e) : B × B × B)‖
  have hq : ‖q‖ ≤ C := le_max_left _ _
  have hd : ‖d‖ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have he : ‖e‖ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hQ : ‖(1/2 : ℝ) • q‖ ≤ (1/2 : ℝ)*C := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left hq (by norm_num)
  have hD : ‖(ν/2) • q+d-e‖ ≤ (ν/2+2)*C := by
    calc
      _ ≤ ‖(ν/2) • q‖+‖d‖+‖e‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ (ν/2)*C+C+C := by
        rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ν/2)]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity)) hd) he
      _ = _ := by ring
  have hE : ‖(-rate/2) • q-e‖ ≤ (rate/2+1)*C := by
    calc
      _ ≤ ‖(-rate/2) • q‖+‖e‖ := norm_sub_le _ _
      _ ≤ (rate/2)*C+C := by
        rw [norm_smul,Real.norm_of_nonpos (by linarith : -rate/2 ≤ 0),neg_div,neg_neg]
        exact add_le_add (mul_le_mul_of_nonneg_left hq (by positivity)) he
      _ = _ := by ring
  rw [cirPerturbedVerticalFluxHardy_bilinear_apply]
  refine (norm_cirPerturbedVerticalFluxHardy_le hν hr j heavy q d e).trans ?_
  have h := add_le_add (add_le_add hQ (mul_le_mul_of_nonneg_left hD (show 0 ≤ K from Real.sqrt_nonneg _)))
    (mul_le_mul_of_nonneg_left hE (show 0 ≤ L from Real.sqrt_nonneg _))
  change (‖(1/2 : ℝ) • q‖+K*‖(ν/2) • q+d-e‖+L*‖(-rate/2) • q-e‖) ≤
    ((1/2 : ℝ)+K*(ν/2+2)+L*(rate/2+1))*C
  have heq : (1/2 : ℝ)*C+K*((ν/2+2)*C)+L*((rate/2+1)*C) =
      ((1/2 : ℝ)+K*(ν/2+2)+L*(rate/2+1))*C := by ring
  exact h.trans_eq heq

variable {T : ℝ}
local notation "τ" => volume.restrict (Set.Ioc 0 T)
local notation "P" => Lp (B × B × B) ⊤ τ

/-- The coefficient field in essential supremum time norm acts on the
square-time physical graph through the bounded vertical current. -/
noncomputable def cirPerturbedVerticalFluxTime : P →L[ℝ] Lp V 2 τ →L[ℝ] Lp H 2 τ :=
  (lpTopOperatorFamily τ 2).comp ((M).compLpL ⊤ τ)

/-- The time-dependent current has the same bound as the spatial family. -/
theorem norm_cirPerturbedVerticalFluxTime_le (c : P) (u : Lp V 2 τ) :
    ‖cirPerturbedVerticalFluxTime (T := T) hν hr j heavy c u‖ ≤
      cirPerturbedVerticalFluxConstant ν rate * ‖c‖ * ‖u‖ := by
  let A := (M).compLpL ⊤ τ
  let L := lpTopOperatorFamily (X := V) (Y := H) τ 2
  have hA : ‖A‖ ≤ cirPerturbedVerticalFluxConstant ν rate :=
    (M).norm_compLpL_le.trans (norm_cirPerturbedVerticalFluxHardy_bilinear_le hν hr j heavy)
  have h := (norm_lpTopOperatorFamily_apply_le (p := 2) (A c)).trans
    ((A.le_opNorm c).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg c)))
  exact ((L (A c)).le_opNorm u).trans (mul_le_mul_of_nonneg_right h (norm_nonneg u))

/-- If the localized coefficient and state paths carry the stated price jets,
the vertical current has the usual binomial product budget. -/
theorem norm_iteratedDeriv_cirPerturbedVerticalFluxTime_le_of_jet_budgets
    {c : ℝ → P} {u : ℝ → Lp V 2 τ} {a : ℝ} {n : ℕ}
    (hc : ContDiff ℝ n c) (hu : ContDiff ℝ n u) {K L : ℝ}
    (hK : ∀ i ≤ n, ‖iteratedDeriv i c a‖ ≤ K)
    (hL : ∀ i ≤ n, ‖iteratedDeriv i u a‖ ≤ L) :
    ‖iteratedDeriv n (fun x => cirPerturbedVerticalFluxTime (T := T) hν hr j heavy (c x) (u x)) a‖ ≤
      (2 : ℝ)^n * cirPerturbedVerticalFluxConstant ν rate * K * L := by
  let G := cirPerturbedVerticalFluxTime (T := T) hν hr j heavy
  let C := cirPerturbedVerticalFluxConstant ν rate
  have hc₀ : 0 ≤ C := by dsimp [C,cirPerturbedVerticalFluxConstant]; positivity
  have hG : ‖G‖ ≤ C := by
    refine ContinuousLinearMap.opNorm_le_bound _ hc₀ fun v => ?_
    exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc₀ (norm_nonneg v)) fun z =>
      norm_cirPerturbedVerticalFluxTime_le hν hr j heavy v z
  exact (norm_iteratedDeriv_bilinear_le_of_jet_budgets G hc hu hG hK hL).trans_eq (by
    dsimp only [C]
    ring)

/-- The actual Bochner representative is the corresponding pointwise
spatial current at almost every date. -/
theorem cirPerturbedVerticalFluxTime_ae (c : P) (u : Lp V 2 τ) :
    cirPerturbedVerticalFluxTime (T := T) hν hr j heavy c u =ᵐ[τ]
      fun t => cirPerturbedVerticalFluxHardy hν hr j heavy (c t).1 (c t).2.1 (c t).2.2 (u t) := by
  let A := (M).compLpL ⊤ τ
  filter_upwards [lpTopOperatorFamily_ae (A c) u,(M).coeFn_compLpL c] with t h₁ h₂
  exact h₁.trans ((congrArg (fun F : V →L[ℝ] H => F (u t)) h₂).trans
    (congrArg (fun F : V →L[ℝ] H => F (u t))
      (cirPerturbedVerticalFluxHardy_bilinear_apply hν hr j heavy (c t).1 (c t).2.1 (c t).2.2)))

end DufetelleMath.MathematicalFinance
