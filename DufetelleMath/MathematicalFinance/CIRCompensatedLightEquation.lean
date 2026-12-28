/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetEquation
import DufetelleMath.MathematicalFinance.CIRZeroCenter
import DufetelleMath.MathematicalFinance.CIRLightFluxEquation

/-! The compensated light graph equation in the spatial energy dual. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {a b ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "G" => cirPhysicalJetTimeGraph ν rate j T false
local notation "F" => cirPhysicalJetSource ν rate j T false
local notation "W" => cirPhysicalJetCoefficient ν rate j T false
local notation "V" => cirPhysicalJetGraph ν rate j false
local notation "Y" => (V →L[ℝ] ℝ)

/-- The time-dependent full light operator, evaluated in the spatial dual.
The projection in the rank term is retained on arbitrary states. -/
theorem cirFullLightEvolution_ae (A D c L q : W) (g : G) :
    cirFullLightEvolution hν hr ξ j A D c L q g =ᵐ[τ] fun t =>
      g.val.2 t + cirFullLinearizedSpatialForm hν hr j ξ (A t) (D t) (c t) (L t) (q t) (g.val.1 t) := by
  let B := cirFullLinearizedBochnerSpatialForm hν hr ξ j A D c L q
  let u := g.val.1
  let w := g.val.2
  let y := lpTopOperatorFamily τ 2 B u
  change (w+y : Lp Y 2 τ) =ᵐ[τ] _
  filter_upwards [Lp.coeFn_add w y,lpTopOperatorFamily_ae B u,
    cirFullLinearizedBochnerSpatialForm_ae hν hr ξ j A D c L q] with t hs hy hb
  change y t = B t (u t) at hy
  change B t = _ at hb
  exact hs.trans (congrArg (w t + ·) (hy.trans (DFunLike.congr_fun hb (u t))))

private theorem congrLightEquation {B₀ Y₀ : Type}
    (P : B₀ → B₀ → B₀ → B₀ → B₀ → Y₀) (R : B₀ → Y₀)
    {a b c d e a' b' c' d' e' : B₀} (ea : a = a') (eb : b = b') (ec : c = c')
    (ed : d = d') (ee : e = e') (h : P a b c d e = R d) : P a' b' c' d' e' = R d' := by
  subst a b c d e
  exact h

variable (ha : 0 < a) (hb : 1 ≤ b) (hT : 0 ≤ T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "A" => BoundedContinuousFunction.const ℝ a
local notation "D" => cirGaussianCompensatedDriftPath (T := T) ha.le hb
local notation "C₀" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
  (cirGaussianCompensatedCorrelationPath (T := T) ha.le hb ν ξ (ν/rate))
local notation "L" => cirGaussianCompensatedOperatorPriceScorePath (T := T) ha.le hb j
local notation "Q" => cirGaussianCompensatedReactionPath (T := T) ha.le hb
local notation "light[" p "]" => cirLightBochnerPriceCoefficient hν hr j hT (cirBoundedPriceCoefficientPath j p)
local notation "P[" g "]" => cirPriceCoefficientLiftWeight hν hr j false (cirBoundedPriceCoefficient j g)
local notation "E" => cirCompensatedJetEquation hν hr ξ ha hb j hT

/-- Recovery of the order-zero compensated equation with the spatial
representatives at the same time and localization center. -/
theorem cirCompensatedJetEquation_light_ae (g : G) (f : F) (h : (E).light g = (E).raw f) :
    ∀ᵐ t ∂τ,
      let s := projIcc 0 T hT t
      g.val.2 t + cirFullLinearizedSpatialForm hν hr j ξ P[A] P[D s] P[C₀ s] P[L s] P[Q s] (g.val.1 t) =
        cirPhysicalFluxPairSource hν hr j false P[L s] 0 (f t) := by
  have he := cirFullLightEvolution_ae hν hr ξ j light[ContinuousMap.const Θ A] light[D] light[C₀]
    light[L] light[Q] g
  have hf := cirPhysicalJetLightLoad_ae hν hr j light[L] f
  let lift := cirLightBochner_eq_lift_ae hν hr j hT
  filter_upwards [he,hf,lift (ContinuousMap.const Θ A),lift D,lift C₀,lift L,lift Q]
    with t hu hv hA hD hC hL hQ
  change (E).light g t = _ at hu
  change (E).raw f t = _ at hv
  have eq := hu.symm.trans ((congrArg (fun y : cirPhysicalJetDual ν rate j T false => y t) h).trans hv)
  exact congrLightEquation
    (fun a b c l r => g.val.2 t + cirFullLinearizedSpatialForm hν hr j ξ a b c l r (g.val.1 t))
    (fun l => cirPhysicalFluxPairSource hν hr j false l 0 (f t)) hA hD hC hL hQ eq

end DufetelleMath.MathematicalFinance
