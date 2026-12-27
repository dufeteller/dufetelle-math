/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantMarginalGraph
import DufetelleMath.MathematicalFinance.CIRCenteredMarginalFluxLift
import Foundations.Analysis.BochnerScalarMultiplication

/-! The physical local current of a lifted scalar marginal and its centered remainder. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirMarginalLiftFluxGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMarginalLiftFluxGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "K" => cirConstantMarginalGraph hν hr j heavy
local notation "W" => (K : Type)
local notation "H" => (Lp ℝ 2 w : Type)
local notation "B" => (Lp ℝ ⊤ w : Type)
local notation "B₂" => (Lp ℝ ⊤ μe : Type)
local notation "M" => cirClosedEnergyMarginal hν hr j heavy
local notation "D" => cirClosedEnergyMarginalDerivative hν hr j heavy

/-- Scalar physical price current of an original-gamma marginal. -/
noncomputable def cirMarginalScalarFlux (a b : B) : W →L[ℝ] H :=
  ((1/2 : ℝ) • (bochnerScalarMul a).comp D+(bochnerScalarMul b).comp M).comp (K).subtypeL

/-- Scalar coefficient of the centered factor profile left by the constant lift. -/
noncomputable def cirMarginalRemainderFlux (a b c : B) : W →L[ℝ] H :=
  cirMarginalScalarFlux hν hr j heavy a (b-ν • c)

private theorem local_lift_flux_algebra {ν rate y : ℝ} (hm : 0 < rate*y/ν)
    (a b c l lx : ℝ) :
    a/2*(Real.sqrt (rate*y/ν)*lx) + (b*(rate*y/ν)+c*(ν-rate*y))*l/Real.sqrt (rate*y/ν) =
      (a/2*lx+b*l)*(Real.sqrt (rate*y/ν))⁻¹ +
        (a/2*lx+(b-ν*c)*l)*(Real.sqrt (rate*y/ν)-(Real.sqrt (rate*y/ν))⁻¹) := by
  let m := rate*y/ν
  let s := Real.sqrt m
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have he : s^2 = m := Real.sq_sqrt hm.le
  have hν : ν ≠ 0 := by
    intro hz
    simp [hz] at hm
  have hym : rate*y = ν*m := by dsimp only [m]; field_simp
  change a/2*(s*lx) + (b*m+c*(ν-rate*y))*l/s =
    (a/2*lx+b*l)*s⁻¹ + (a/2*lx+(b-ν*c)*l)*(s-s⁻¹)
  rw [hym,← he]
  field_simp
  ring

private theorem cirMarginalScalarFlux_ae (a b : B) (u : W) :
    cirMarginalScalarFlux hν hr j heavy a b u =ᵐ[w] fun x =>
      a x/2*D u.val x+b x*M u.val x := by
  let X := bochnerScalarMul a (D u.val)
  let Y := bochnerScalarMul b (M u.val)
  change ((1/2 : ℝ) • X+Y : H) =ᵐ[w] _
  filter_upwards [Lp.coeFn_add ((1/2 : ℝ) • X) Y,Lp.coeFn_smul (1/2 : ℝ) X,
    bochnerScalarMul_ae a (D u.val),bochnerScalarMul_ae b (M u.val)] with x he hx hX hY
  rw [he,Pi.add_apply,hx,Pi.smul_apply,show X x = _ from hX,show Y x = _ from hY]
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

/-- The normalized horizontal current of the constant marginal lift is the
inverse-root lift of the scalar price flux plus the centered remainder. -/
theorem cirLocalHorizontalFlux_constantMarginal_split
    (a b c : B₂) (a₀ b₀ c₀ : B)
    (ha : a =ᵐ[μe] fun z => a₀ z.1) (hb : b =ᵐ[μe] fun z => b₀ z.1)
    (hc : c =ᵐ[μe] fun z => c₀ z.1) (u : W) :
    cirLocalHorizontalFlux hν hr j heavy a b c u.val =
      cirRankOneFactorLift hν hr j heavy true (cirMarginalScalarFlux hν hr j heavy a₀ b₀ u) +
        cirCenteredMarginalFluxLift hν hr j heavy (cirMarginalRemainderFlux hν hr j heavy a₀ b₀ c₀ u) := by
  let γ := gammaMeasure ν rate
  let σ (y : ℝ) := if heavy then 1+y else 1
  let η := γ.withDensity (fun y => ENNReal.ofReal (σ y))
  let _ : IsFiniteMeasure η := cirFactorEnergyMeasure_finite hν hr heavy
  let proj := Measure.quasiMeasurePreserving_fst (μ := w) (ν := η)
  let S := cirClosedEnergyGraph_component ν rate μe
  let f := cirMarginalScalarFlux hν hr j heavy a₀ b₀ u
  let g := cirMarginalRemainderFlux hν hr j heavy a₀ b₀ c₀ u
  let R := cirRankOneFactorLift hν hr j heavy true f
  let N := cirCenteredMarginalFluxLift hν hr j heavy g
  apply Lp.ext
  filter_upwards [cirLocalHorizontalFlux_ae hν hr j heavy a b c u.val,
    cirConstantMarginalGraph_component_ae hν hr j heavy u 0,
    cirConstantMarginalGraph_component_ae hν hr j heavy u 1,
    cirConstantMarginalGraph_component_ae hν hr j heavy u 2,
    ha,hb,hc,cirEnergyMeasure_ae_factor_pos hν j heavy,
    Lp.coeFn_add R N,cirRankOneFactorLift_ae hν hr j heavy true f,
    cirCenteredMarginalFluxLift_ae hν hr j heavy g,
    proj.ae_eq_comp (cirMarginalScalarFlux_ae hν hr j heavy a₀ b₀ u),
    proj.ae_eq_comp (cirMarginalScalarFlux_ae hν hr j heavy a₀ (b₀-ν • c₀) u),
    proj.ae_eq_comp (Lp.coeFn_sub b₀ (ν • c₀)),proj.ae_eq_comp (Lp.coeFn_smul ν c₀)]
    with z hF h0 h1 h2 haz hbz hcz hz hadd hR hN hf hg hb0 hsc
  have hm : 0 < rate*z.2/ν := div_pos (mul_pos hr hz) (lt_trans zero_lt_one hν)
  change S 0 u.val z = M u.val z.1 at h0
  change S 1 u.val z = Real.sqrt (rate*z.2/ν)*D u.val z.1 at h1
  change S 2 u.val z = 0 at h2
  change f z.1 = a₀ z.1/2*D u.val z.1+b₀ z.1*M u.val z.1 at hf
  change g z.1 = a₀ z.1/2*D u.val z.1+(b₀-ν • c₀ : B) z.1*M u.val z.1 at hg
  change (b₀-ν • c₀ : B) z.1 = b₀ z.1-(ν • c₀ : B) z.1 at hb0
  change (ν • c₀ : B) z.1 = ν • c₀ z.1 at hsc
  change R z = _ at hR
  change N z = _ at hN
  rw [hF,hadd,Pi.add_apply,h0,h1,h2,haz,hbz,hcz,hR,hN,hf,hg,hb0,hsc]
  simpa only [Bool.true_eq,ite_true,mul_zero,add_zero,smul_eq_mul] using
    local_lift_flux_algebra hm (a₀ z.1) (b₀ z.1) (c₀ z.1) (M u.val z.1) (D u.val z.1)

end DufetelleMath.MathematicalFinance
