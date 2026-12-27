/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPointwiseStationaryJetSystem
import DufetelleMath.MathematicalFinance.CIRLocalBaseGarding
import DufetelleMath.MathematicalFinance.CIRLightFluxEquation
import DufetelleMath.MathematicalFinance.CIRZeroCenter

/-! The light zero-trace equation at the stationary reference, recovered
at almost every time without time continuity in the price supremum norm. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {a b ν rate T r : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T

private theorem evolutionWithMultiplier_ae
    {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : X →L[ℝ] (X →L[ℝ] ℝ)) (B : Lp (X →L[ℝ] (X →L[ℝ] ℝ)) ⊤ τ)
    (Q : H →L[ℝ] (X →L[ℝ] ℝ)) (P : X →L[ℝ] H) (M : Lp H 2 τ →L[ℝ] Lp H 2 τ)
    (m : ℝ → H →L[ℝ] H) (hM : ∀ u : Lp H 2 τ, ∀ᵐ t ∂τ, M u t = m t (u t))
    (g : zeroTraceTimeGraph (μ := τ) J 0) :
    zeroTraceEvolutionWithMultiplier J B Q P M g =ᵐ[τ] fun t =>
      g.val.2 t + B t (g.val.1 t) + Q (m t (P (g.val.1 t))) := by
  let x := g.val.1
  let w := g.val.2
  let y := lpTopOperatorFamily τ 2 B x
  let z := P.compLpL 2 τ x
  let f := Q.compLpL 2 τ (M z)
  change (w+y+f : Lp (X →L[ℝ] ℝ) 2 τ) =ᵐ[τ] _
  filter_upwards [Lp.coeFn_add (w+y) f,Lp.coeFn_add w y,lpTopOperatorFamily_ae B x,
    Q.coeFn_compLpL (M z),hM z,P.coeFn_compLpL x] with t hs ht hy hf hm hz
  change y t = B t (x t) at hy
  change z t = P (x t) at hz
  change f t = Q (M z t) at hf
  rw [hs,Pi.add_apply,ht,Pi.add_apply,hy,hf,hm,hz]

section Form

variable (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "H" => cirPhysicalJetPivot ν rate j false
local notation "V" => cirPhysicalJetGraph ν rate j false
local notation "G" => cirPhysicalJetTimeGraph ν rate j T false
local notation "W" => cirPhysicalJetCoefficient ν rate j T false
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "M₀" => ((Lp H 2 τ : Type) →L[ℝ] (Lp H 2 τ : Type))
local notation "m" => lpTopMultiplier μe 2

/-- The diagonal determined by a time-space multiplier agrees with the
full spatial operator applied at each date, without requiring the
covariance slices to form a Bochner path in the essential supremum norm. -/
theorem cirFullLightEvolutionWithMultiplier_ae (A D L q : W) (l : B)
    (hL : ∀ᵐ t ∂τ, L t = l) (M : M₀) (c : ℝ → B)
    (hM : ∀ u : Lp H 2 τ, ∀ᵐ t ∂τ, M u t = m (c t) (u t)) (g : G) :
    cirFullLightEvolutionWithMultiplier hν hr ξ j A D L q l M g =ᵐ[τ] fun t =>
      g.val.2 t + cirFullLinearizedSpatialForm hν hr j ξ (A t) (D t) (c t) l (q t) (g.val.1 t) := by
  let Γ := cirFullLinearizedBochnerSpatialForm hν hr ξ j A D 0 L q
  let Q := cirCovarianceTest hν hr j false l
  let P := cirFullLightCovarianceFlux hν hr j
  have H₀ := evolutionWithMultiplier_ae (cirPhysicalJetMass ν rate j false) Γ Q P M
    (fun t => m (c t)) hM g
  refine H₀.trans ?_
  filter_upwards [cirFullLinearizedBochnerSpatialForm_ae hν hr ξ j A D 0 L q,hL,
    Lp.coeFn_zero B ⊤ τ] with t ht hl hz
  change (0 : W) t = 0 at hz
  change Γ t = _ at ht
  let x := g.val.1 t
  let Z (b l' : B) := cirFullLinearizedSpatialForm hν hr j ξ (A t) (D t) b l' (q t) x
  have he : Γ t x = Z 0 l := (DFunLike.congr_fun ht x).trans (congrArg₂ Z hz hl)
  have he' : Z (c t) l - Z 0 l = Q (m (c t) (P x)) :=
    cirFullLinearizedSpatialForm_sub_zero_covariance_apply hν hr ξ j (A t) (D t) (c t) l (q t) x
  exact (add_assoc _ _ _).trans (congrArg (g.val.2 t + ·)
    ((congrArg (· + Q (m (c t) (P x))) he).trans (sub_eq_iff_eq_add'.mp he').symm))

/-- The nonlocal rank term moves to the right of the local equation
with a positive sign. This works on the whole graph. -/
theorem cirLocalSpatialForm_eq_add_projectedRank_of_full (A D c L q : B) (x : V)
    (w f : V →L[ℝ] ℝ) (he : w + cirFullLinearizedSpatialForm hν hr j ξ A D c L q x = f) :
    w + cirLocalSpatialForm hν hr ξ j false A D c L 0 q x =
      f + cirFullLightProjectedRankSource hν hr j A D c L x := by
  let β := cirFullLinearizedSpatialForm hν hr j ξ A D c L q x
  let R := cirFullLightProjectedRankSource hν hr j A D c L x
  have he' : β + R = cirLocalSpatialForm hν hr ξ j false A D c L 0 q x :=
    DFunLike.congr_fun (cirFullLinearizedSpatialForm_add_projectedRank_eq_local hν hr j ξ A D c L q) x
  exact (congrArg (w + ·) he'.symm).trans
    ((add_assoc w β R).symm.trans (congrArg (· + R) he))

end Form

section Stationary

variable (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (hT : 0 ≤ T)
  (ρ : Icc (0 : ℝ) T → ℝ → ℝ) (hρb : ∀ t x, |ρ t x| ≤ r) (hρx : ∀ t, ContDiff ℝ 1 (ρ t))

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "H" => cirPhysicalJetPivot ν rate j false
local notation "V" => cirPhysicalJetGraph ν rate j false
local notation "G" => cirPhysicalJetTimeGraph ν rate j T false
local notation "F" => cirPhysicalJetSource ν rate j T false
local notation "W" => cirPhysicalJetCoefficient ν rate j T false
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "M₀" => cirStationaryCovarianceMultiplier hν hr j false hT a ξ ρ
local notation "m" => lpTopMultiplier μe 2
local notation "P[" g "]" => cirPriceCoefficientLiftWeight hν hr j false (cirBoundedPriceCoefficient j g)
local notation "K" => cirLocalBaseCovarianceSlice ρ ν rate a ξ hρb hρx
local notation "C[" t "]" => P[K (projIcc 0 T hT t)]
local notation "A" => ContinuousMap.const Θ (BoundedContinuousFunction.const ℝ a)
local notation "D" => cirStationaryBoundedPriceDriftPath (T := T) ha.le (zero_le_one.trans hb)
local notation "L" => cirStationaryOperatorPriceScorePath (T := T) (zero_le_one.trans hb) j
local notation "Q" => (0 : C(Θ,BoundedContinuousFunction ℝ ℝ))
local notation "lift[" p "]" => cirLightBochnerPriceCoefficient hν hr j hT (cirBoundedPriceCoefficientPath j p)
local notation "ℓ" => cirStationaryOperatorScoreClass hb hν hr j false hT
local notation "hCov" => IsCIRStationaryCovarianceMultiplier (ν := ν) (rate := rate) j false hT a ξ ρ M₀

/-- Identify the action of the time-space multiplier at almost every date
with the same covariance slice used by the local Gårding estimate. -/
theorem cirStationaryCovarianceMultiplier_light_slice (hM : hCov) (u : Lp H 2 τ) :
    ∀ᵐ t ∂τ, M₀ u t = m C[t] (u t) := by
  filter_upwards [hM u] with t ht
  let s := projIcc 0 T hT t
  have he : m C[t] (u t) =ᵐ[μe] fun z => C[t] z * u t z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable C[t]) (ae_norm_le_Lp_top C[t]) (u t)
  apply Lp.ext
  filter_upwards [ht,he,cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae j hν hr false (K s)]
    with z hprod hclass hz
  have hz' : C[t] z = Real.sqrt a * ξ * Real.sqrt (rate / ν) * ρ s z.1 := hz
  exact hprod.trans ((congrArg (· * u t z) hz'.symm).trans hclass.symm)

/-- The order-one regularity needed to form each physical slice follows
from the price assumptions at any of the prescribed orders. -/
theorem cirPointwiseStationary_contDiff_one (s : ℕ)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t))) (t : Θ) :
    ContDiff ℝ 1 (ρ t) := by
  change ContDiff ℝ (↑(1 : ℕ)) (ρ t)
  refine contDiff_nat_iff_iteratedDeriv.mpr ⟨?_,?_⟩
  · exact fun k hk => (hρ k (by omega) t).continuous
  · exact fun k hk => hρ k (by omega) t

include hρb in
private theorem covariance_light_of_pointwise
    (ht : ∀ x, Continuous (fun t => ρ t x)) (s : ℕ) (hs : 4 ≤ s)
    {M : ℝ} (hM : 0 ≤ M) (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) : hCov := by
  obtain ⟨c,hc,hm,_⟩ := exists_cirStationaryPointwiseApproximants ρ ht hρb s hs hM hρ hρB
  exact (cirStationaryCovarianceMultiplier_limit_of_pointwise hν hr j false hT a ξ c hm hc).1

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "α" => P[BoundedContinuousFunction.const ℝ a]
local notation "δ[" s "]" => P[D s]
local notation "λ₀[" s "]" => P[L s]
local notation "q₀" => P[(0 : BoundedContinuousFunction ℝ ℝ)]
local notation "Full" => cirFullLinearizedSpatialForm hν hr j ξ
local notation "Raw" => cirPhysicalFluxPairSource hν hr j false
local notation "Local" => cirLocalSpatialForm hν hr ξ j false
local notation "Rank" => cirFullLightProjectedRankSource hν hr j

private theorem stationaryDiagonal_ae (hM : hCov) (g : G) :
    cirStationaryInitialLightDiagonalLimit ha hb hν hr ξ j hT M₀ g =ᵐ[τ] fun t =>
      let s := projIcc 0 T hT t
      g.val.2 t + Full α δ[s] C[t] λ₀[s] q₀ (g.val.1 t) := by
  have H₀ := cirFullLightEvolutionWithMultiplier_ae hν hr ξ j lift[A] lift[D] lift[L] lift[Q] ℓ
    (cirStationaryOperatorScoreClass_light_ae hb hν hr j hT) M₀ (fun t => C[t])
    (cirStationaryCovarianceMultiplier_light_slice hν hr ξ j hT ρ hρb hρx hM) g
  refine H₀.trans ?_
  let liftAE := cirLightBochner_eq_lift_ae hν hr j hT
  filter_upwards [liftAE A,liftAE D,liftAE Q] with t hA hD hQ
  let Z (a d q : B) := Full a d C[t] ℓ q (g.val.1 t)
  have hz := congr (congrArg₂ Z hA hD) hQ
  exact congrArg (g.val.2 t + ·) hz

private theorem stationaryRaw_ae (f : F) :
    cirStationaryInitialLightLoad hb hν hr j hT f =ᵐ[τ] fun t =>
      Raw λ₀[projIcc 0 T hT t] 0 (f t) := by
  refine (cirPhysicalJetLightLoad_ae hν hr j lift[L] f).trans ?_
  filter_upwards [cirLightBochner_eq_lift_ae hν hr j hT L] with t ht
  exact congrArg (fun l : B => Raw l 0 (f t)) ht

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
local notation "Eqn" => cirPointwiseStationaryJetEquation ha hb hν hr ξ j hT ρ

/-- Under the identified covariance multiplier, the full stationary
light equation holds as an identity in the energy dual. -/
theorem cirPointwiseStationaryJetEquation_light_ae_of_multiplier (hM : hCov) (f : F) (g : G)
    (heq : (Eqn).light g = (Eqn).raw f) :
    ∀ᵐ t ∂τ,
      let s := projIcc 0 T hT t
      g.val.2 t + Full α δ[s] C[t] λ₀[s] q₀ (g.val.1 t) = Raw λ₀[s] 0 (f t) := by
  have he : cirStationaryInitialLightDiagonalLimit ha hb hν hr ξ j hT M₀ g =
      cirStationaryInitialLightLoad hb hν hr j hT f := heq
  have h := stationaryDiagonal_ae ha hb hν hr ξ j hT ρ hρb hρx hM g
  exact h.symm.trans ((EventuallyEq.of_eq (congrArg (fun w : cirPhysicalJetDual ν rate j T false =>
    (w : ℝ → V →L[ℝ] ℝ)) he)).trans (stationaryRaw_ae hb hν hr j hT f))

/-- The full stationary light equation on the zero-trace graph, in the
energy dual at almost every date. Only pointwise time continuity is used. -/
theorem cirPointwiseStationaryJetEquation_light_ae
    (ht : ∀ x, Continuous (fun t => ρ t x)) (s : ℕ) (hs : 4 ≤ s)
    {M : ℝ} (hM : 0 ≤ M) (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M)
    (f : F) (g : G) (heq : (Eqn).light g = (Eqn).raw f) :
    let c := cirLocalBaseCovarianceSlice ρ ν rate a ξ hρb (cirPointwiseStationary_contDiff_one ρ s hρ)
    ∀ᵐ t ∂τ,
      let z := projIcc 0 T hT t
      g.val.2 t + Full α δ[z] P[c z] λ₀[z] q₀ (g.val.1 t) = Raw λ₀[z] 0 (f t) :=
  cirPointwiseStationaryJetEquation_light_ae_of_multiplier ha hb hν hr ξ j hT ρ hρb
    (cirPointwiseStationary_contDiff_one ρ s hρ)
    (covariance_light_of_pointwise hν hr ξ j hT ρ hρb ht s hs hM hρ hρB) f g heq

/-- The same equation with the projected rank-one term on the right, in
the form used for the positivity argument. No centering is required. -/
theorem cirPointwiseStationaryJetEquation_local_ae
    (ht : ∀ x, Continuous (fun t => ρ t x)) (s : ℕ) (hs : 4 ≤ s)
    {M : ℝ} (hM : 0 ≤ M) (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M)
    (f : F) (g : G) (heq : (Eqn).light g = (Eqn).raw f) :
    let c := cirLocalBaseCovarianceSlice ρ ν rate a ξ hρb (cirPointwiseStationary_contDiff_one ρ s hρ)
    ∀ᵐ t ∂τ,
      let z := projIcc 0 T hT t
      g.val.2 t + Local α δ[z] P[c z] λ₀[z] 0 q₀ (g.val.1 t) =
        Raw λ₀[z] 0 (f t) + Rank α δ[z] P[c z] λ₀[z] (g.val.1 t) := by
  intro c
  have he := cirPointwiseStationaryJetEquation_light_ae ha hb hν hr ξ j hT ρ hρb ht s hs hM hρ hρB f g heq
  filter_upwards [he] with t h
  let z := projIcc 0 T hT t
  exact cirLocalSpatialForm_eq_add_projectedRank_of_full hν hr ξ j α δ[z] P[c z] λ₀[z] q₀
    (g.val.1 t) (g.val.2 t) (Raw λ₀[z] 0 (f t)) h

end Stationary
end DufetelleMath.MathematicalFinance
