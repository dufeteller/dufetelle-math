/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSignedWitnesses
import DufetelleMath.MathematicalFinance.CIRScalarJointContinuity
import Foundations.Analysis.TimeEnergyOperator
import DufetelleMath.MathematicalFinance.CIRSmallIncrementPhysical
import DufetelleMath.MathematicalFinance.CIRMarketCoefficientIntegrals

/-! Uniform price regularity and the covariance multiplier for a fixed calibrated market. -/

open MeasureTheory Set
open scoped NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

/-- The two relative moments and the quoted variance each have a positive
lower bound. Their ratio determines both multipliers. -/
theorem IsCIRRelativeCalibration.variance_bounds {Ω : Type} {h m k w y : Ω → ℝ}
    (he : IsCIRRelativeCalibration h m k w y) (z : Ω) :
    1 + w z ∈ Icc (1/6) (9/2) ∧ 1+y z = Real.sqrt (1+w z) := by
  obtain ⟨hh,hm,hk,_,hw,hy⟩ := he z
  refine ⟨⟨?_,(le_abs_self _).trans (he.multiplier_bounds z).1⟩,by rw [hw,hy]⟩
  rw [hw, le_div_iff₀ (by linarith only [(abs_le.mp hk).1] : 0 < 1+k z)]
  have h₁ : 1/2 ≤ 1+h z := by linarith only [(abs_le.mp hh).1]
  have h₂ : 1/2 ≤ 1+m z := by linarith only [(abs_le.mp hm).1]
  have hp := mul_le_mul h₁ h₂ (by norm_num) (by linarith only [h₁])
  linarith only [hp,(abs_le.mp hk).2]

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)

local notation "Θ" => Icc (0 : ℝ) T
local notation "cl" => clampTimeInterval hT.le

/-- The scalar bounds for the physical price variance, extended by constant
values in time outside the horizon. Here δ bounds the first price derivative
of the relative increment. -/
def HasCIRFrozenPriceBounds (ν rate a₀ δ : ℝ) (w y : Θ × ℝ → ℝ) : Prop :=
  let a := fun z : ℝ × ℝ => (rate/ν)*(a₀*(1+w (cl z.1,z.2)))
  Measurable a ∧
  (∀ t x : ℝ, a (t,x) ∈ Icc (a₀*(rate/ν)/6) (9/2*(rate/ν)*a₀)) ∧
  (∀ t : ℝ, LipschitzWith ((rate/ν)*a₀*δ).toNNReal (fun x => a (t,x))) ∧
  ∀ t x : ℝ, 1+y (cl t,x) = Real.sqrt (1+w (cl t,x))

include hν hr in
theorem IsCIRRelativeCalibration.frozenPriceBounds {a₀ δ : ℝ} (ha : 0 < a₀)
    {h m k w y : Θ × ℝ → ℝ} (he : IsCIRRelativeCalibration h m k w y)
    (hw : Continuous w) (hd : ∀ t : Θ, Differentiable ℝ fun x => w (t,x))
    (hb : ∀ t : Θ, ∀ x, |deriv (fun u => w (t,u)) x| ≤ δ) :
    HasCIRFrozenPriceBounds hT ν rate a₀ δ w y := by
  have hrν : 0 < rate / ν := div_pos hr (zero_lt_one.trans hν)
  have hscale : 0 ≤ rate/ν*a₀ := mul_nonneg hrν.le ha.le
  unfold HasCIRFrozenPriceBounds
  intro a
  refine ⟨?_,?_,?_,fun t x => (he.variance_bounds (cl t,x)).2⟩
  · have hcl : Continuous (fun z : ℝ × ℝ => (cl z.1,z.2)) :=
      ((cl).continuous.comp continuous_fst).prodMk continuous_snd
    exact (continuous_const.mul
      (continuous_const.mul (continuous_const.add (hw.comp hcl)))).measurable
  · intro t x
    have H := (he.variance_bounds (cl t,x)).1
    change (rate/ν)*(a₀*(1+w (cl t,x))) ∈ _
    constructor
    · convert! mul_le_mul_of_nonneg_left H.1 hscale using 1 <;> ring
    · convert! mul_le_mul_of_nonneg_left H.2 hscale using 1 <;> ring
  · intro t
    have H (x : ℝ) : HasDerivAt (fun u => a (t,u))
        ((rate/ν)*(a₀*deriv (fun u => w (cl t,u)) x)) x :=
      (((hd (cl t) x).hasDerivAt.const_add 1).const_mul a₀).const_mul (rate/ν)
    refine lipschitzWith_of_nnnorm_deriv_le (fun x => (H x).differentiableAt) ?_
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖deriv (fun u => a (t,u)) x‖ ≤ _
    rw [(H x).deriv,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hrν,abs_of_pos ha,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hb _ _) hscale).trans (Real.le_coe_toNNReal _)

variable (n : ℕ)

local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "Eval[" hs "," z "]" => fun t : Θ × ℝ => scalarPriceRepresentative hT.le hs z t.1 t.2
local notation "D[" tol "]" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹) * tol

include hν hr in
theorem cirFrozenPriceBounds (hs : 2 ≤ n+1) {a₀ tol : ℝ} (ha : 0 < a₀)
    {h m k : Θ × ℝ → ℝ} (w y : Z) (hsmall : IsCIRIncrementBound hT n w y tol)
    (he : IsCIRRelativeCalibration h m k Eval[hs,w] Eval[hs,y]) :
    HasCIRFrozenPriceBounds hT ν rate a₀ D[tol] Eval[hs,w] Eval[hs,y] :=
  IsCIRRelativeCalibration.frozenPriceBounds hν hr hT ha he
    (continuous_scalarPriceRepresentative hT.le hs w)
    (fun t x => (hasDerivAt_scalarPriceRepresentative hT.le hs w t x).differentiableAt)
    (fun t x => (scalarPriceRepresentative_pair_value_deriv_le hT.le hs w y
      (ε := tol) hsmall t x).2.1)

variable [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "m₀" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "m₁" => (cirRelativeFactorScalarMomentProfiles hν hr).1

/-- Transfer the bounds to the analytic pair identified by the observed
moments. The matching condition is unfolded as in the marginal identity. -/
theorem HasCIRSignedWitnesses.frozenPriceBounds (hs : 2 ≤ n+1) {a₀ tol : ℝ} (ha : 0 < a₀)
    {b g c e : ℕ → ℝ → ℝ → ℝ} {P : ∀ i : ℤ, CIRPhysicalJetEquation ν rate (i : ℝ) T}
    {stationary : Bool} {h : CIRWeakMarket T (n+1)} {x : X}
    (hw : HasCIRSignedWitnesses hν hr hT n hs b g c e P stationary tol h x)
    (l : Z × Z)
    (hl : ∀ m k w y : Z,
      (∀ j t i, cirScalarMomentRead hT n j t i m = cirPairedMomentTrace hν hr hT n m₀ j t i x) →
      (∀ j t i, cirScalarMomentRead hT n j t i k = cirPairedMomentTrace hν hr hT n m₁ j t i x) →
      IsCIRRelativeCalibration (@cirWeakMarketValue T (n+1) h) Eval[hs,m] Eval[hs,k] Eval[hs,w] Eval[hs,y] →
      (w,y) = l) :
    HasCIRFrozenPriceBounds hT ν rate a₀ D[tol] Eval[hs,l.1] Eval[hs,l.2] := by
  refine hw.elim fun m h₁ => h₁.elim fun k h₂ => h₂.elim fun v h₃ => h₃.elim fun r h₄ =>
    h₄.elim fun w h₅ => h₅.elim fun y h₆ => h₆.elim fun f h₇ => h₇.elim fun center h₈ =>
    h₈.elim fun pure h₉ => h₉.elim fun product h₁₀ => h₁₀.elim fun rank ho => ?_
  have hi := ho.2.2.2
  have he := hl m k w y ho.1 ho.2.1 hi.2.1
  subst l
  exact cirFrozenPriceBounds hν hr hT n hs ha w y hi.1 hi.2.1

end DufetelleMath.MathematicalFinance
