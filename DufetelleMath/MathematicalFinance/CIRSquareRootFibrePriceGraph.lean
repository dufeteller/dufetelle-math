/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ProductL2SmoothPriceJet
import DufetelleMath.MathematicalFinance.CIRProductPivotSections
import DufetelleMath.MathematicalFinance.CIRWeightedHardy

/-! Weighted Hilbert-valued price Sobolev graph for the square-root CIR energy observation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ContDiff ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirSqrtFibrePriceGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirSqrtFibrePriceGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "w" => cirPriceBandWeight j
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "P" => (Lp ℝ 2 μe : Type)
local notation "S" => cirProductPivotSections hν hr j heavy
local notation "L" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "D" => (Real.sqrt (ν/rate) • cirClosedEnergyGraph_component ν rate μe 1)

private theorem continuous_cirSqrtFibrePriceWeight : Continuous w := by
  unfold cirPriceBandWeight
  fun_prop

private theorem positive_cirSqrtFibrePriceWeight (x : ℝ) : 0 < w x := Real.exp_pos _

local notation "K" => weightedHilbertPriceSobolevGraph (H := Lp ℝ 2 γ)
  (continuous_cirSqrtFibrePriceWeight j) (positive_cirSqrtFibrePriceWeight j)

include hν hr in
private theorem sqrt_factor_price_rescale (y : ℝ) :
    Real.sqrt (ν/rate)*Real.sqrt (rate*y/ν) = Real.sqrt y := by
  have hν₀ : 0 < ν := lt_trans zero_lt_one hν
  have h : rate*y/ν = (rate/ν)*y := by ring
  rw [h,Real.sqrt_mul (div_nonneg hr.le hν₀.le),← mul_assoc,← Real.sqrt_mul (div_nonneg hν₀.le hr.le)]
  rw [show ν/rate*(rate/ν) = 1 by field_simp [hr.ne',hν₀.ne'],Real.sqrt_one,one_mul]

private theorem cirSquareRootFibrePriceGraph_on_test (φ : cirInteriorTests) :
    let u := cirInteriorTestOnGraph ν rate μe φ
    (S (L u),S (D u)) ∈ K := by
  intro u
  let _ : IsFiniteMeasure γ := cirFactorEnergyMeasure_finite hν hr heavy
  let F (z : ℝ × ℝ) := Real.sqrt z.2*φ.val z
  let G (z : ℝ × ℝ) := Real.sqrt z.2*fderiv ℝ φ.val z (1,0)
  have hφ : ContDiff ℝ ∞ φ.val := φ.property.1
  have hφC : HasCompactSupport φ.val := φ.property.2.1
  have hF : Continuous F := (Real.continuous_sqrt.comp continuous_snd).mul hφ.continuous
  have hGrad : Continuous (fun z => fderiv ℝ φ.val z (1,0)) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hG : Continuous G := (Real.continuous_sqrt.comp continuous_snd).mul hGrad
  have hFC : HasCompactSupport F := hφC.mul_left
  have hGC : HasCompactSupport G := (hφC.fderiv_apply (𝕜 := ℝ) (1,0)).mul_left
  have hFRep : L u =ᵐ[μe] F := by
    filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u,
      cirClosedEnergyGraph_component_on_test ν rate μe 0 φ] with z h₀ h₁
    change L u z = Real.sqrt z.2 * cirClosedEnergyGraph_component ν rate μe 0 u z at h₀
    have h₁' : cirClosedEnergyGraph_component ν rate μe 0 u z = φ.val z := h₁
    exact h₀.trans (congrArg (Real.sqrt z.2 * ·) h₁')
  have hGRep : D u =ᵐ[μe] G := by
    let X := cirClosedEnergyGraph_component ν rate μe 1
    let k := Real.sqrt (ν/rate)
    filter_upwards [Lp.coeFn_smul k (X u),cirClosedEnergyGraph_component_on_test ν rate μe 1 φ]
      with z hk hx
    have hD : D u = k • X u := rfl
    have hX : X u z = Real.sqrt (rate*z.2/ν)*fderiv ℝ φ.val z (1,0) := hx
    change D u z = G z
    rw [hD,hk,Pi.smul_apply,smul_eq_mul,hX,← mul_assoc,sqrt_factor_price_rescale hν hr]
  have hDeriv (x y : ℝ) : HasDerivAt (fun s => F (s,y)) (G (x,y)) x :=
    (((hφ.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).const_mul (Real.sqrt y))
  exact productL2Section_mem_weightedHilbertPriceSobolevGraph γ
    (continuous_cirSqrtFibrePriceWeight j) (positive_cirSqrtFibrePriceWeight j)
    (L u) (D u) F G hFRep hGRep hF hG hFC hGC hDeriv

/-- The factor-valued sections of `√y u` and `√y ∂ₓu` form a bounded image
of the closed CIR energy graph in the Hilbert-valued weak price Sobolev graph. -/
noncomputable def cirSquareRootFibrePriceGraphMap : V →L[ℝ] K := by
  let I := (S).toContinuousLinearMap
  let M := (I.comp L).prod (I.comp D)
  refine M.codRestrict _ ?_
  intro u
  refine (denseRange_cirInteriorTestOnGraph ν rate μe).induction_on u
    ((isClosed_weightedHilbertPriceSobolevGraph (H := Lp ℝ 2 γ)
      (continuous_cirSqrtFibrePriceWeight j) (positive_cirSqrtFibrePriceWeight j)).preimage M.continuous) ?_
  intro φ
  exact cirSquareRootFibrePriceGraph_on_test hν hr j heavy φ

end DufetelleMath.MathematicalFinance
