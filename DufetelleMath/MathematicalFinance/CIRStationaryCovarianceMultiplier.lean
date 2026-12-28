/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerPriceMultiplierLimit
import DufetelleMath.MathematicalFinance.CIRStationaryPricePathGarding
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Identification of the strong covariance multiplier by its pointwise values. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

/-- Identify an iterated L² limit with a pointwise limit, taking a subsequence
in time first and then, for each admissible time, a spatial subsequence. -/
theorem iteratedLp_two_limit_ae {Z D : Type*} [MeasurableSpace Z] [MeasurableSpace D]
    {μ : Measure Z} {τ : Measure D} {u : ℕ → Lp (Lp ℝ 2 μ) 2 τ} {v : Lp (Lp ℝ 2 μ) 2 τ}
    (hu : Tendsto u atTop (𝓝 v)) (F : ℕ → D → Z → ℝ) (G : D → Z → ℝ)
    (hF : ∀ n, ∀ᵐ t ∂τ, u n t =ᵐ[μ] F n t)
    (hG : ∀ t z, Tendsto (fun n => F n t z) atTop (𝓝 (G t z))) :
    ∀ᵐ t ∂τ, v t =ᵐ[μ] G t := by
  obtain ⟨k,hk,h⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  filter_upwards [h,ae_all_iff.mpr hF] with t ht htF
  obtain ⟨l,hl,hh⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [hh,ae_all_iff.mpr htF] with z hz hzF
  exact tendsto_nhds_unique hz (((hG t z).comp (hk.comp hl).tendsto_atTop).congr'
    (Eventually.of_forall fun i => (hzF (k (l i))).symm))

end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool) (hT : 0 ≤ T) (a ξ : ℝ)

local notation "Θ" => Icc (0 : ℝ) T
local notation "A" => C(Θ, BoundedContinuousFunction ℝ ℝ)
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (Lp H 2 τ : Type)
local notation "Cov[" b "]" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ b
local notation "M[" b "]" => cirBochnerBoundedPriceMultiplier hν hr j heavy hT Cov[b]
local notation "c₀" => (Real.sqrt a * ξ * Real.sqrt (rate / ν))

/-- Multiplication on the stationary pivot, specified without any approximating sequence. -/
def IsCIRStationaryCovarianceMultiplier (ρ₀ : Θ → ℝ → ℝ) (M : V →L[ℝ] V) : Prop :=
  ∀ u : V, ∀ᵐ t ∂τ, M u t =ᵐ[μ] fun z => c₀ * ρ₀ (projIcc 0 T hT t) z.1 * u t z

local notation "P[" b "]" => IsCIRStationaryCovarianceMultiplier (ν := ν) (rate := rate) j heavy hT a ξ b

/-- Two operators realizing the same field of correlations coincide. -/
theorem IsCIRStationaryCovarianceMultiplier.unique {ρ₀ : Θ → ℝ → ℝ} {M N : V →L[ℝ] V}
    (hM : P[ρ₀] M) (hN : P[ρ₀] N) : M = N := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [hM u,hN u] with t hm hn
  exact Lp.ext (hm.trans hn.symm)

/-- The covariance multiplier is canonical whenever the correlation admits
bounded pointwise approximation. -/
noncomputable def cirStationaryCovarianceMultiplier (_hν : 1 < ν) (_hr : 0 < rate)
    (j : ℝ) (heavy : Bool) (hT : 0 ≤ T) (a ξ : ℝ) (ρ₀ : Θ → ℝ → ℝ) :
    (Lp (Lp ℝ 2 (cirEnergyMeasure ν rate j heavy)) 2 τ : Type) →L[ℝ]
      (Lp (Lp ℝ 2 (cirEnergyMeasure ν rate j heavy)) 2 τ : Type) :=
  Classical.epsilon (IsCIRStationaryCovarianceMultiplier (ν := ν) (rate := rate) j heavy hT a ξ ρ₀)

local notation "M₀[" b "]" => cirStationaryCovarianceMultiplier hν hr j heavy hT a ξ b

/-- On continuous paths, the native multiplier is the pointwise product
with the normalized physical covariance. -/
theorem isCIRStationaryCovarianceMultiplier_bounded (b : A) :
    P[fun t x => b t x] M[b] := by
  intro u
  let q := cirBochnerPriceCoefficientWeight hν hr j heavy hT (cirBoundedPriceCoefficientPath j Cov[b])
  filter_upwards [bochnerBilinearMixed_ae (lpTopMultiplier μ 2) q u,
    cirBochnerBoundedPriceCoefficientPath_ae hν hr j heavy hT Cov[b]] with t ht hb
  have he : M[b] u t = lpTopMultiplier μ 2 (q t) (u t) := ht
  rw [he]
  have h : lpTopMultiplier μ 2 (q t) (u t) =ᵐ[μ] fun z => q t z * u t z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable (q t)) (ae_norm_le_Lp_top (q t)) (u t)
  filter_upwards [h,hb] with z hz hq
  exact hz.trans (congrArg (fun y : ℝ => y * u t z) hq)

/-- The pivot operator, its norm bound, and the convergence on the continuous
dual follow from bounded pointwise approximation of the correlation. -/
theorem cirStationaryCovarianceMultiplier_limit_of_pointwise
    (ρ : ℕ → A) {r : ℝ} (hB : ∀ n t x, |ρ n t x| ≤ r) {ρ₀ : Θ → ℝ → ℝ}
    (hρ : ∀ t x, Tendsto (fun n => ρ n t x) atTop (𝓝 (ρ₀ t x))) :
    P[ρ₀] M₀[ρ₀] ∧ ‖M₀[ρ₀]‖ ≤ ‖c₀‖ * r ∧ HasStrongTransposeLimit (fun n => M[ρ n]) M₀[ρ₀] := by
  have hr0 : 0 ≤ r := (abs_nonneg _).trans (hB 0 ⟨0,left_mem_Icc.mpr hT⟩ 0)
  have hBounds (n : ℕ) : ‖Cov[ρ n]‖ ≤ ‖c₀‖ * r := by
    have hK := mul_nonneg (norm_nonneg c₀) hr0
    refine (ContinuousMap.norm_le _ hK).mpr fun t =>
      (BoundedContinuousFunction.norm_le hK).mpr fun x => ?_
    change ‖c₀ * ρ n t x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (hB n t x)) (norm_nonneg _)
  obtain ⟨L,hLnorm,hL⟩ :=
    exists_cirBochnerBoundedPriceMultiplier_strongTransposeLimit_of_pointwise hν hr j heavy hT
      (fun n => Cov[ρ n]) hBounds (ρ := fun t x => c₀ * ρ₀ t x)
      (fun t x => (hρ t x).const_mul c₀)
  have hRep : P[ρ₀] L := by
    intro u
    refine iteratedLp_two_limit_ae (hL.1 u)
      (fun n t z => c₀ * ρ n (projIcc 0 T hT t) z.1 * u t z) _
      (fun n => isCIRStationaryCovarianceMultiplier_bounded hν hr j heavy hT a ξ (ρ n) u) ?_
    intro t z
    exact ((hρ _ z.1).const_mul c₀).mul_const (u t z)
  have hCanon : P[ρ₀] M₀[ρ₀] := Classical.epsilon_spec (show ∃ L, P[ρ₀] L from ⟨L,hRep⟩)
  rw [IsCIRStationaryCovarianceMultiplier.unique j heavy hT a ξ hCanon hRep]
  exact ⟨hRep,hLnorm,hL⟩

/-- Strong convergence of normalized covariance multipliers and their
transposes, with the same target for every bounded pointwise approximation. -/
theorem hasStrongTransposeLimit_cirStationaryCovarianceMultiplier
    (ρ : ℕ → A) {r : ℝ} (hB : ∀ n t x, |ρ n t x| ≤ r) {ρ₀ : Θ → ℝ → ℝ}
    (hρ : ∀ t x, Tendsto (fun n => ρ n t x) atTop (𝓝 (ρ₀ t x))) :
    HasStrongTransposeLimit (fun n => M[ρ n]) M₀[ρ₀] :=
  (cirStationaryCovarianceMultiplier_limit_of_pointwise hν hr j heavy hT a ξ ρ hB hρ).2.2

end DufetelleMath.MathematicalFinance
