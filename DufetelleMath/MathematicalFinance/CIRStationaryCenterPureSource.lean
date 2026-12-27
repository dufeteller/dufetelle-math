/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPureSourceOperator
import DufetelleMath.MathematicalFinance.CIRWeakFluxJetExt

/-! The pure source of the unit scalar field has a uniform square-root horizon bound. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
attribute [local instance] cirScalarPriceWeight_finite

variable {T : ℝ} (hT : 0 ≤ T)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "σ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos
local notation "Z[" s "]" => cirScalarBochnerJetDomain hT s
local notation "jet[" s "," z "]" => cirScalarBochnerJet hT s z
local notation "M₀" => Real.sqrt cirUniformScalarPriceMass.toReal
local notation "B₀" => Real.sqrt T * M₀

/-- Only the square-time part, and not the uniform-in-time trace norm, enters
the fixed-vector flux estimate. -/
private theorem norm_unit_time_coordinate (s : ℕ) (j : ℤ) :
    ‖(weightedScalarPriceTimeJet_constant (hw j) (hp j) hT s 1).val.2‖ ≤ B₀ := by
  let W := weightedScalarPriceJet_constant (hw j) (hp j) (s+1) 1
  have ht : (τ).real univ = T := by
    rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,
      sub_zero,ENNReal.toReal_ofReal hT]
  have hw₁ : ‖W‖ ≤ M₀ := by
    refine (norm_weightedScalarPriceJet_constant (hw j) (hp j) (s+1) 1).trans_le ?_
    refine (Lp.norm_const_le 2 (σ[j]) (1 : ℝ)).trans ?_
    rw [norm_one,one_mul,show 1 / (2 : ℝ≥0∞).toReal = (1/2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow,measureReal_def]
    exact Real.sqrt_le_sqrt (ENNReal.toReal_mono cirUniformScalarPriceMass_ne_top
      (cirScalarPriceWeight_univ_le j))
  refine (Lp.norm_const_le 2 τ W).trans ?_
  rw [ht,show 1 / (2 : ℝ≥0∞).toReal = (1/2 : ℝ) by norm_num,← Real.sqrt_eq_rpow,mul_comm]
  exact mul_le_mul_of_nonneg_left hw₁ (Real.sqrt_nonneg _)

/-- The physical reference scalar has order-zero trace one at every time and center. -/
def IsCIRScalarCenter (s : ℕ) (z : Z[s]) : Prop :=
  ∀ (j : ℤ) (t : Icc (0 : ℝ) T), ((z.val j).val.1 t).val 0 =ᵐ[volume] fun _ => (1 : ℝ)

theorem exists_cirScalarCenter (s : ℕ) : ∃ z : Z[s], IsCIRScalarCenter hT s z := by
  obtain ⟨z,_,hz⟩ := exists_cirUniformScalarPriceTimeSpace_constant hT s 1
  exact ⟨z,hz⟩

variable {hT} {s : ℕ}

/-- The additional weak derivative in square time obeys the same estimate. -/
theorem IsCIRScalarCenter.norm_bochner_le {z : Z[s]} (hz : IsCIRScalarCenter hT s z)
    (j : ℤ) (d : ℕ) (hd : d ≤ s+1) :
    ‖jet[s,z] j d‖ ≤ B₀ := by
  have he : z.val j = weightedScalarPriceTimeJet_constant (hw j) (hp j) hT s 1 := by
    apply weightedScalarPriceTimeJet_trace_injective (hw j) (hp j) hT s
    apply ContinuousMap.ext
    intro t
    apply weightedScalarPriceJet_value_injective (hw j) (hp j) s
    apply Lp.ext
    have hac : σ[j] ≪ volume := withDensity_absolutelyContinuous _ _
    exact hac.ae_eq ((hz j t).trans
      (weightedScalarPriceTimeJet_constant_ae (hw j) (hp j) hT s 1 t).symm)
  let k : Fin (s+2) := ⟨d,Nat.lt_succ_of_le hd⟩
  let L := weightedScalarPriceJet_coordinate (hw j) (hp j) (s+1) k
  have hL : ‖L.compLpL 2 τ‖ ≤ 1 :=
    L.norm_compLpL_le.trans (norm_weightedScalarPriceJet_coordinate_le (hw j) (hp j) (s+1) k)
  refine (congrArg norm (cirScalarBochnerJet_apply hT s z j hd)).trans_le ?_
  rw [he]
  exact ((L.compLpL 2 τ).le_of_opNorm_le hL _).trans ((one_mul _).le.trans
    (norm_unit_time_coordinate hT s j))

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "γ[" w "]" =>
  (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if w then 1+y else 1))
local notation "H[" w "]" => (Lp ℝ 2 γ[w] : Type)
local notation "G[" w "]" => cirSquareRootGammaFibre hν hr w
local notation "Y[" w "]" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 (cirEnergyMeasure ν rate (i : ℝ) w)) 2 τ)
local notation "R" => cirFactorFibreRestrictHeavy ν rate
local notation "Coeffs" => (ℕ → ℝ → ℝ → ℝ)

/-- The reference has small square-time jets at both weights while retaining
the original compatibility across weights. -/
theorem IsCIRScalarCenter.fibrePair {z : Z[s]} (hz : IsCIRScalarCenter hT s z) :
    IsCIRFibreJetPair R (cirFixedFibreJet G[false] jet[s,z]) (cirFixedFibreJet G[true] jet[s,z])
      s (‖G[false]‖ * B₀) (‖G[true]‖ * B₀) := by
  let _ : IsFiniteMeasure (γ[true]) := cirFactorEnergyMeasure_finite hν hr true
  refine ⟨?_,?_,(isCIRFibreJetPair_pureScalar hT s z hν hr).agree⟩
  · exact isCIRFibreJet_fixed G[false] hz.norm_bochner_le
      (cirScalarBochnerJet_ae hT s z) (cirScalarBochnerJet_weakTest hT s z)
  · exact (isCIRFibreJet_fixed G[true] hz.norm_bochner_le
      (cirScalarBochnerJet_ae hT s z) (cirScalarBochnerJet_weakTest hT s z)).truncate (Nat.le_succ s)

variable [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

private theorem exists_centerPivot (n : ℕ) {z : Z[n+1]} (hz : IsCIRScalarCenter hT (n+1) z)
    {b c : Coeffs} {D A : ℝ}
    (hb : IsCIRBoundedPriceJet τ b (n+1) D) (hc : IsCIRBoundedPriceJet τ c (n+1) A) :
    ∃ (u : Y[false]) (u' : Y[true]), IsCIRTwoWeightPivotJet u u' n
        (cirFirstOrderFibreBudget (n+1) D A (‖G[false]‖ * B₀))
        (cirFirstOrderFibreBudget n D A (‖G[true]‖ * B₀)) ∧
      IsCIRPurePivotSource hν hr hT true (n+1) z b c u' := by
  let _ : IsFiniteMeasure (γ[false]) := cirFactorEnergyMeasure_finite hν hr false
  let _ : IsFiniteMeasure (γ[true]) := cirFactorEnergyMeasure_finite hν hr true
  obtain ⟨u,v,hu,_,ev⟩ := (hz.fibrePair hν hr).exists_firstOrder hb hc
  refine ⟨_,_,isCIRTwoWeightPivotJet_of_pair hν hr hu,?_⟩
  intro i
  filter_upwards [ev i,cirFibrePivotTimeInverse_section_ae hν hr (i : ℝ) true (v i 0),
    cirFixedFibreJet_ae G[true] jet[n+1,z] i 1,cirFixedFibreJet_ae G[true] jet[n+1,z] i 0]
    with t ht he hd he₀
  filter_upwards [ht,hd,he₀] with x hx hx₁ hx₀
  refine (congrArg (fun p : Lp H[true] 2 (σ[i]) => p x) he).trans (hx.trans ?_)
  rw [hx₁,hx₀,add_smul,mul_smul,mul_smul]

local notation "J[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "N[" n "]" => @cirPairedFluxJetNorm ν rate T hν hr ι₀ ι₁ n
local notation "P[" n "]" => @IsCIRPairedPureSource ν rate T hν hr hT ι₀ ι₁ n

/-- The order-independent time factor is separated from the coefficient budget. -/
noncomputable def cirPureCenterBudget (n : ℕ) (a Q C : ℝ) :=
  cirPairedPureSourceBudget hν hr n a Q C * M₀

omit ι₀ ι₁ in
private theorem centerBudget_le (n : ℕ) (a Q C : ℝ) :
    cirPairedPureSourceBound hν hr n a Q C B₀ B₀ ≤ cirPureCenterBudget hν hr n a Q C * Real.sqrt T := by
  have hB : 0 ≤ B₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (cirPairedPureSourceBound_le hν hr n a Q C hB hB).trans_eq ?_
  rw [max_self, cirPureCenterBudget, mul_assoc, mul_comm (Real.sqrt T)]

/-- Every realization of the pure flux at the unit input has the small-time
estimate. No extra smoothness in time is required of the coefficients. -/
theorem IsCIRScalarCenter.norm_pureSource_le (n : ℕ) {z : Z[n+1]}
    (hz : IsCIRScalarCenter hT (n+1) z) (a : ℝ)
    {q c : Coeffs} {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    {U : J[n]} (hu : P[n] z z (cirConstantCoefficientJet a) (cirPriceSourceValueJet a q)
      c (cirCovarianceSourceValueJet c q) U) :
    N[n] U ≤ cirPureCenterBudget hν hr n a Q C * Real.sqrt T := by
  obtain ⟨f₀,f₁,hf,ef⟩ := exists_centerPivot hν hr n hz
    (isCIRBoundedPriceJet_const τ (n+1) a) (isCIRBoundedPriceJet_priceValue a hq)
  obtain ⟨g₀,g₁,hg,eg⟩ := exists_centerPivot hν hr n hz
    (hc.truncate (Nat.le_succ (n+1))) (isCIRBoundedPriceJet_covarianceValue hc hq)
  obtain ⟨V,hV,_,ev⟩ := exists_cirPairedFluxJet_of_pivots hν hr n hf hg
  have he : U = V := by
    obtain ⟨_,_,_,_,_,eu,_,ef',_,eg'⟩ := hu
    refine @cirPairedFluxJet_ext_heavy_zero ν rate T hν hr ι₀ ι₁ n U V (fun j => ?_)
    exact (eu j 0).trans ((congrArg₂ bochnerPair (ef'.value_eq ef j) (eg'.value_eq eg j)).trans
      (ev j 0).symm)
  exact (congrArg N[n] he).trans_le (hV.trans (centerBudget_le hν hr n a Q C))

variable {T₀ b : ℝ} (a₀ ξ : ℝ)

/-- The coefficient of the square-root horizon is the same on every initial interval. -/
noncomputable def cirStationaryPureCenterBudget (b : ℝ) (n : ℕ) (M : ℝ) :=
  cirPureCenterBudget hν hr n (cirNormalizedPriceFactor ν rate a₀)
    (cirStationaryPriceScoreJetBound b (n+1)) (|ξ * Real.sqrt (a₀ * rate / ν)| * M)

omit ι₀ ι₁ in
theorem cirStationaryPureCenterBudget_nonneg (b : ℝ) (n : ℕ) (M : ℝ) :
    0 ≤ cirStationaryPureCenterBudget hν hr a₀ ξ b n M :=
  mul_nonneg (cirPairedPureSourceBudget_nonneg hν hr n _ _ _) (Real.sqrt_nonneg _)

variable (hb : 1 ≤ b) (hT₀ : 0 ≤ T₀) (ρ : Icc (0 : ℝ) T₀ → ℝ → ℝ)
  (ht : ∀ x, Continuous (fun t => ρ t x)) (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
  (hρ : ∀ k < n+1+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
  (hρB : ∀ k ≤ n+1+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M)

local notation "a" => cirNormalizedPriceFactor ν rate a₀
local notation "q" => cirStationaryPriceScoreJet b
local notation "c" => cirPointwiseCovarianceJet ν rate a₀ ξ hT₀ ρ
local notation "P₀[" z "," u "]" => P[n] z z (cirConstantCoefficientJet a) (cirPriceSourceValueJet a q)
  c (cirCovarianceSourceValueJet c q) u

include hb ht hM hρ hρB

/-- Stationary specialization for arbitrary pointwise-continuous correlations.
Clamping the coefficients to the reference interval makes the bound uniform in T. -/
theorem IsCIRScalarCenter.norm_stationaryPureSource_le {z : Z[n+1]}
    (hz : IsCIRScalarCenter hT (n+1) z) {U : J[n]} (hu : P₀[z,U]) :
    N[n] U ≤ cirStationaryPureCenterBudget hν hr a₀ ξ b n M * Real.sqrt T :=
  hz.norm_pureSource_le hν hr n a (isCIRBoundedPriceJet_stationaryScore hb (n+1) τ)
    (isCIRBoundedPriceJet_pointwiseCovariance τ ν rate a₀ ξ hT₀ ρ ht (n+1) hM hρ hρB) hu

variable (hT)

/-- Existence at the center together with the small-time estimate in the
norm of the full two-weight input. -/
theorem cirPointwiseStationary_exists_pureCenter :
    ∃ (z : Z[n+1]) (U : J[n]), IsCIRScalarCenter hT (n+1) z ∧ P₀[z,U] ∧
      N[n] U ≤ cirStationaryPureCenterBudget hν hr a₀ ξ b n M * Real.sqrt T := by
  obtain ⟨z,hz⟩ := exists_cirScalarCenter hT (n+1)
  have he := cirScalar_priceCovarianceSource hν hr hT n a₀ z z
    (isCIRBoundedPriceJet_stationaryScore hb (n+1) τ)
    (isCIRBoundedPriceJet_pointwiseCovariance τ ν rate a₀ ξ hT₀ ρ ht (n+1) hM hρ hρB)
  obtain ⟨U,hu,_⟩ := he.exists_bounded
  exact ⟨z,U,hz,hu,hz.norm_stationaryPureSource_le hν hr a₀ ξ hb hT₀ ρ ht n hM hρ hρB hu⟩

end DufetelleMath.MathematicalFinance
