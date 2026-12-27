/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRankFluxPriceCenters
import DufetelleMath.MathematicalFinance.CIRConstantMeanProjector
import DufetelleMath.MathematicalFinance.CIRSpatialFormContinuity

/-! Factor-constant realization of the projected rank current on the light energy graph. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "η" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if (false : Bool) then 1+y else 1))
local notation "K" => cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0
local notation "Kx" => cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1
local notation "M" => cirClosedEnergyMarginal hν hr j false
local notation "Mx" => cirClosedEnergyMarginalDerivative hν hr j false
local notation "P" => cirClosedConstantMeanLift hν hr j false
local notation "S" => cirClosedEnergyGraph_component ν rate μe
local notation "C" => ContinuousLinearMap.id ℝ V-P

private theorem rankProfile_on_test (v : cirInteriorTests) :
    let J := cirInteriorTestOnGraph ν rate μe v
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      K J =ᵐ[w] f ∧ Kx J =ᵐ[w] deriv f := by
  intro J
  let γ := gammaMeasure ν rate
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  let m (y : ℝ) := rate*y/ν
  obtain ⟨hv₀, hvC, -⟩ : ContDiff ℝ ∞ v.val ∧ HasCompactSupport v.val ∧
      tsupport v.val ⊆ {z : ℝ × ℝ | 0 < z.2} := v.prop
  let F (z : ℝ × ℝ) := m z.2*v.val z
  let f (x : ℝ) := ∫ y, F (x,y) ∂γ
  have hm : ContDiff ℝ ∞ (fun z : ℝ × ℝ => m z.2) := by unfold m; fun_prop
  have hF : ContDiff ℝ ∞ F := hm.mul hv₀
  have hFC : HasCompactSupport F := hvC.mul_left
  obtain ⟨hf,hfC,hDeriv⟩ := DufetelleMath.Analysis.smooth_compactSupport_marginal_projection γ hF hFC
  have hF' (x : ℝ) : deriv f x = ∫ y, m y*fderiv ℝ v.val (x,y) (1,0) ∂γ := by
    rw [hDeriv]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      have h₁ := ((show Differentiable ℝ m from by unfold m; fun_prop) y).hasFDerivAt.comp (x,y)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y)))
      have h₂ := (hv₀.differentiable (by simp) (x,y)).hasFDerivAt
      change fderiv ℝ F (x,y) (1,0) = _
      rw [show fderiv ℝ F (x,y) = _ from (h₁.fun_mul h₂).fderiv]
      simp
  obtain ⟨hK,hKx⟩ := cirClosedEnergyFactorMoment_on_test hν hr j false v
  exact ⟨f,hf,hfC,hK,hKx.trans (ae_of_all _ fun x => (hF' x).symm)⟩

private noncomputable def rankProfileField : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 μe := by
  let E := EuclideanSpace ℝ (Fin 3)
  let e (i : Fin 3) : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 i (1 : ℝ))
  have : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  have : IsFiniteMeasure η := cirFactorEnergyMeasure_finite hν hr false
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 η := memLp_const 1
  let T := cirRankOneFactorLift hν hr j false false
  exact ((e 0).compLpL 2 μe).comp ((productL2TensorRight w h1).comp K)+((e 1).compLpL 2 μe).comp (T.comp Kx)

private theorem rankProfileField_ae (u : V) :
    rankProfileField hν hr j u =ᵐ[μe] cirConstantPriceJet ν rate (K u) (Kx u) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let e (i : Fin 3) : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 i (1 : ℝ))
  have : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  have : IsFiniteMeasure η := cirFactorEnergyMeasure_finite hν hr false
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 η := memLp_const 1
  let m := K u
  let d := Kx u
  let p := productL2TensorRight w h1 m
  let q := cirRankOneFactorLift hν hr j false false d
  let P₀ := (e 0).compLpL 2 μe p
  let Q := (e 1).compLpL 2 μe q
  change (P₀+Q : Lp E 2 μe) =ᵐ[μe] cirConstantPriceJet ν rate m d
  filter_upwards [Lp.coeFn_add P₀ Q,(e 0).coeFn_compLpL p,(e 1).coeFn_compLpL q,
    productL2TensorRight_ae w h1 m,cirRankOneFactorLift_ae hν hr j false false d] with z hs hP hQ hp hq
  change P₀ z = e 0 (p z) at hP
  change Q z = e 1 (q z) at hQ
  change p z = m z.1*1 at hp
  change q z = d z.1*Real.sqrt (rate*z.2/ν) at hq
  rw [hs,Pi.add_apply,hP,hQ,hp,hq,mul_one]
  ext i
  have he (b c : ℝ) (i : Fin 3) : (e 0 b+e 1 c).ofLp i =
      b * (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) i+c * (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) i := rfl
  rw [he]
  fin_cases i <;> simp [cirConstantPriceJet,mul_comm]

/-- Lift the normalized first factor moment as a constant-in-factor graph element. -/
noncomputable def cirRankProfileLift : V →L[ℝ] V := by
  let E := EuclideanSpace ℝ (Fin 3)
  let R := rankProfileField hν hr j
  have : IsFiniteMeasure η := cirFactorEnergyMeasure_finite hν hr false
  have : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  refine R.codRestrict _ fun u => ?_
  have hClosed : IsClosed (cirClosedEnergyGraph ν rate μe : Set (Lp E 2 μe)) :=
    (cirInteriorTestJetLinearMap ν rate μe).range.isClosed_topologicalClosure
  refine (denseRange_cirInteriorTestOnGraph ν rate μe).induction_on u (hClosed.preimage R.continuous) ?_
  intro v
  let x := cirInteriorTestOnGraph ν rate μe v
  obtain ⟨l,hl,hc,h₀,h₁⟩ := rankProfile_on_test hν hr j v
  have hL : MemLp l 2 w := hl.continuous.memLp_of_hasCompactSupport hc
  have hD : MemLp (deriv l) 2 w :=
    ((hl.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_deriv_one).memLp_of_hasCompactSupport hc.deriv
  have h := memLp_cirConstantPriceJet hν hr j false hL hD
  have e : R x = h.toLp (cirConstantPriceJet ν rate l (deriv l)) := by
    apply Lp.ext
    let hP := Measure.quasiMeasurePreserving_fst (μ := w) (ν := η)
    filter_upwards [rankProfileField_ae hν hr j x,hP.ae_eq_comp h₀,hP.ae_eq_comp h₁,
      h.coeFn_toLp] with z hz hL' hD' hJ
    change R x z = cirConstantPriceJet ν rate (K x) (Kx x) z at hz
    change K x z.1 = l z.1 at hL'
    change Kx x z.1 = deriv l z.1 at hD'
    rw [hz,hJ]
    simp only [cirConstantPriceJet,hL',hD']
  change R x ∈ cirClosedEnergyGraph ν rate μe
  rw [e]
  exact cirConstantPriceJet_mem_closedEnergyGraph hν hr j false l hl hc h

local notation "R" => cirRankProfileLift hν hr j

theorem cirRankProfileLift_ae (u : V) :
    (R u).val =ᵐ[μe] cirConstantPriceJet ν rate (K u) (Kx u) :=
  rankProfileField_ae hν hr j u

theorem cirRankProfileLift_component_ae (u : V) (i : Fin 3) :
    S i (R u) =ᵐ[μe] fun z => cirConstantPriceJet ν rate (K u) (Kx u) z i := by
  let Q := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  filter_upwards [Q.coeFn_compLpL (R u).val,cirRankProfileLift_ae hν hr j u] with z hs hz
  change (Q.compLpL 2 μe (R u).val) z = _
  rw [hs,hz]
  rfl

private theorem rankProfile_flux_algebra {y : ℝ} (hm : 0 < rate*y/ν) (a d c k kx : ℝ) :
    (a/2)*kx*Real.sqrt (rate*y/ν) + (ν/2*c)*k*(Real.sqrt (rate*y/ν))⁻¹ +
      (d-ν/2*c)*k*Real.sqrt (rate*y/ν) =
    a/2*(Real.sqrt (rate*y/ν)*kx) + (d*(rate*y/ν)+(1/2*c)*(ν-rate*y))*k/Real.sqrt (rate*y/ν) := by
  let m := rate*y/ν
  let s := Real.sqrt m
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have he : s^2 = m := Real.sq_sqrt hm.le
  have hν' : ν ≠ 0 := fun h => by simp [h] at hm
  have hym : rate*y = ν*m := by dsimp only [m]; field_simp
  change (a/2)*kx*s + (ν/2*c)*k*s⁻¹ + (d-ν/2*c)*k*s =
    a/2*(s*kx) + (d*m+(1/2*c)*(ν-rate*y))*k/s
  rw [hym,← he]
  field_simp
  ring

/-- On a factor-constant moment profile the local current with half covariance
is exactly the rank-one current of the original state. -/
theorem cirLinearizedRankOneFlux_eq_local_rankProfile (a d c : B) (u : V) :
    cirLinearizedRankOneFlux hν hr j false a d c u =
      cirLocalHorizontalFlux hν hr j false a d ((1/2:ℝ) • c) (R u) := by
  apply Lp.ext
  filter_upwards [cirLinearizedRankOneFlux_coefficients_ae hν hr j false a d c u,
    cirLocalHorizontalFlux_ae hν hr j false a d ((1/2:ℝ) • c) (R u),
    cirRankProfileLift_component_ae hν hr j u 0,cirRankProfileLift_component_ae hν hr j u 1,
    cirRankProfileLift_component_ae hν hr j u 2,Lp.coeFn_smul (1/2:ℝ) c,
    cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false] with z hA hB h₀ h₁ h₂ hc hy
  change ((1/2:ℝ) • c : B) z = (1/2:ℝ) * c z at hc
  change S 0 (R u) z = K u z.1 at h₀
  change S 1 (R u) z = Real.sqrt (rate*z.2/ν)*Kx u z.1 at h₁
  change S 2 (R u) z = 0 at h₂
  rw [hA,hB,h₀,h₁,h₂,hc,mul_zero,add_zero]
  exact rankProfile_flux_algebra (div_pos (mul_pos hr hy) (zero_lt_one.trans hν)) _ _ _ _ _

/-- Both normalized moments recover the original scalar jet of a constant marginal lift. -/
theorem cirRankProfileMoments_constantMeanLift (u : V) :
    K (P u) = M u ∧ Kx (P u) = Mx u := by
  let γ := gammaMeasure ν rate
  let m (y : ℝ) := rate*y/ν
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  have hm : (∫ y, m y ∂γ) = 1 :=
    (DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr).1
  have hAC := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j false)
  have hcomp (i : Fin 3) : S i (P u) =ᵐ[μe] fun z => cirConstantPriceJet ν rate (M u) (Mx u) z i := by
    let Q := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
    filter_upwards [Q.coeFn_compLpL (P u).val,cirClosedConstantMeanLift_ae hν hr j false u] with z hs hz
    change (Q.compLpL 2 μe (P u).val) z = _
    rw [hs,hz]
    rfl
  have hx (i : Fin 3) := Measure.ae_ae_of_ae_prod (hAC.ae_eq (hcomp i))
  constructor
  · apply Lp.ext
    filter_upwards [cirClosedEnergyFactorMoment_ae hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0 (P u),hx 0]
      with x hk hs
    have e : (fun y => m y*S 0 (P u) (x,y)) =ᵐ[γ] fun y => m y*M u x := by
      filter_upwards [hs] with y hy
      exact congrArg (m y * ·) hy
    change K (P u) x = ∫ y, m y*S 0 (P u) (x,y) ∂γ at hk
    rw [hk,integral_congr_ae e,integral_mul_const,hm,one_mul]
  · apply Lp.ext
    filter_upwards [cirClosedEnergyFactorMoment_ae hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1 (P u),hx 1]
      with x hk hs
    have e : (fun y => Real.sqrt (m y)*S 1 (P u) (x,y)) =ᵐ[γ] fun y => m y*Mx u x := by
      filter_upwards [hs,ae_nonneg_gammaMeasure ν rate] with y hy hy₀
      change S 1 (P u) (x,y) = Real.sqrt (m y)*Mx u x at hy
      have hmy : 0 ≤ m y := div_nonneg (mul_nonneg hr.le hy₀) (zero_lt_one.trans hν).le
      rw [hy,← mul_assoc,Real.mul_self_sqrt hmy]
    change Kx (P u) x = ∫ y, Real.sqrt (m y)*S 1 (P u) (x,y) ∂γ at hk
    rw [hk,integral_congr_ae e,integral_mul_const,hm,one_mul]

/-- The factor-constant jet of the centered moment of an arbitrary light state. -/
noncomputable def cirProjectedRankProfile : V →L[ℝ] V := (R).comp C

local notation "Z" => cirProjectedRankProfile hν hr j

/-- Centering subtracts the original gamma marginal and its price derivative. -/
theorem cirProjectedRankProfile_components (u : V) :
    (S 0 (Z u) =ᵐ[μe] fun z => K u z.1 - M u z.1) ∧
    (S 1 (Z u) =ᵐ[μe] fun z => Real.sqrt (rate*z.2/ν)*(Kx u z.1 - Mx u z.1)) ∧
    S 2 (Z u) = 0 := by
  have : IsFiniteMeasure η := cirFactorEnergyMeasure_finite hν hr false
  let hP := Measure.quasiMeasurePreserving_fst (μ := w) (ν := η)
  obtain ⟨h₀,h₁⟩ := cirRankProfileMoments_constantMeanLift hν hr j u
  have hk : K (C u) = K u - M u := by
    change K (u-P u) = _
    rw [map_sub,h₀]
  have hx : Kx (C u) = Kx u - Mx u := by
    change Kx (u-P u) = _
    rw [map_sub,h₁]
  have h (i : Fin 3) := cirRankProfileLift_component_ae hν hr j (C u) i
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h 0,hP.ae_eq_comp (Lp.coeFn_sub (K u) (M u))] with z hz hp
    change S 0 (Z u) z = K (C u) z.1 at hz
    rw [hz,hk]
    exact hp
  · filter_upwards [h 1,hP.ae_eq_comp (Lp.coeFn_sub (Kx u) (Mx u))] with z hz hp
    change S 1 (Z u) z = Real.sqrt (rate*z.2/ν)*Kx (C u) z.1 at hz
    rw [hz,hx]
    exact congrArg (Real.sqrt (rate*z.2/ν) * ·) hp
  · apply Lp.ext
    filter_upwards [h 2,Lp.coeFn_zero ℝ 2 μe] with z hz h0
    change S 2 (Z u) z = 0 at hz
    rw [hz,h0]
    rfl

/-- The projected rank current uses exactly the centering projection of the full form. -/
theorem cirLinearizedRankOneFlux_projected_eq_local (a d c : B) (u : V) :
    cirLinearizedRankOneFlux hν hr j false a d c (C u) =
      cirLocalHorizontalFlux hν hr j false a d ((1/2:ℝ) • c) (Z u) :=
  cirLinearizedRankOneFlux_eq_local_rankProfile hν hr j a d c (C u)

end DufetelleMath.MathematicalFinance
