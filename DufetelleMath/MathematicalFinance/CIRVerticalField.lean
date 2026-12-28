/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVerticalBoundedRead
import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalGarding
import DufetelleMath.MathematicalFinance.CIRFluxSourcePriceShift

/-! Light-band realization of the vertical source as a small form on the total state. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal Topology ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)

local notation "D" => cirFactorDirections T
local notation "E" => cirFactorDirectionE
local notation "G" => cirFactorDirectionD
local notation "R" => cirFactorDirectionB
local notation "r[" t "]" => projIcc 0 T hT t
local notation "M[" ξ "," p "]" => cirVerticalCurrentValue ν rate hT ξ (E p) (R p)

section Spatial

variable (j : ℝ)

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" d "]" => cirClosedEnergyGraph_component ν rate μ d

include hν in
private theorem factorFieldClass (a : ℝ → ℝ) (ha : ContinuousOn a (Ioi 0)) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ y, 0 < y → ‖a y‖ ≤ C) :
    ∃ b : B, ‖b‖ ≤ C ∧ ∀ᵐ z ∂μ, b z = a z.2 := by
  let f (z : ℝ × ℝ) := a z.2
  have hy : ∀ᵐ z ∂μ, 0 < z.2 := cirEnergyMeasure_ae_factor_pos hν j false
  have hm : AEStronglyMeasurable f μ := by
    have ho : IsOpen {z : ℝ × ℝ | 0 < z.2} := isOpen_lt continuous_const continuous_snd
    have h : ContinuousOn f {z : ℝ × ℝ | 0 < z.2} :=
      ha.comp continuous_snd.continuousOn (fun _ hz => hz)
    exact (h.aestronglyMeasurable ho.measurableSet).mono_measure
      (le_of_eq (Measure.restrict_eq_self_of_ae_mem hy).symm)
  have he : ∀ᵐ z ∂μ, ‖f z‖ ≤ C := hy.mono fun z hz => hb z.2 hz
  have hl := memLp_top_of_bound hm C he
  refine ⟨hl.toLp f,?_,hl.coeFn_toLp⟩
  rw [Lp.norm_toLp,eLpNorm_exponent_top hm]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound he)

include hν in
/-- The three bounded coefficients for the vertical Hardy map. Its first
coefficient is twice the transformed volatility increment. -/
theorem exists_cirVerticalFieldClasses (p : D) (s : Icc (0 : ℝ) T) :
    ∃ q d b : B, ‖(q,d,b)‖ ≤ 2 * ‖p‖ ∧
      ∀ᵐ z ∂μ, q z = 2 * E p s z.2 ∧ d z = G p s z.2 ∧ b z = R p s z.2 := by
  obtain ⟨he,hb,hd,_,hG⟩ := cirFactorDirections_spec p
  have hc : ContinuousOn (G p s) (Ioi 0) := by
    rw [funext (hG s)]
    have h : ContDiffOn ℝ ∞ (deriv (E p s)) (Ioi 0) :=
      (he.smooth s).deriv_of_isOpen isOpen_Ioi (by simp)
    exact continuousOn_id.mul h.continuousOn
  obtain ⟨q,hq,eq⟩ := factorFieldClass hν (rate := rate) j (fun y => 2 * E p s y)
    (continuousOn_const.mul (he.smooth s).continuousOn) (show 0 ≤ 2 * ‖p‖ by positivity)
    (fun y hy => by rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                    exact mul_le_mul_of_nonneg_left (he.bound s y hy) (by norm_num))
  obtain ⟨d,hD,ed⟩ := factorFieldClass hν (rate := rate) j (G p s) hc (norm_nonneg p)
    (fun y hy => by rw [hG]; exact hd s y hy)
  obtain ⟨b,hB,eb⟩ := factorFieldClass hν (rate := rate) j (R p s)
    (hb.smooth s).continuousOn (norm_nonneg p) (hb.bound s)
  have hp := le_mul_of_one_le_left (norm_nonneg p) one_le_two
  exact ⟨q,d,b,max_le hq ((max_le hD hB).trans hp),eq.and (ed.and eb)⟩

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

/-- A purely vertical flux has no dependence on the price score. -/
theorem cirPhysicalFluxPairSource_vertical (q d b L : B) (v : V) :
    cirPhysicalFluxPairSource hν hr j false L 0
      (0, cirPerturbedVerticalFluxHardy hν hr j false q d b v) =
    cirPerturbedVerticalEnergyForm hν hr j false (q,d,b) 0 v := by
  let X := cirEnergyFluxTestCoordinate hν hr j false false
    (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L)
  let Y := S[2] + cirFluxTestScoreCoefficientMap hν hr j false true 0
  let F := cirPerturbedVerticalFluxHardy hν hr j false q d b
  change (innerSL ℝ (0 : H)).comp X + (innerSL ℝ (F v)).comp Y =
    (innerSL ℝ (F v)).comp Y + (innerSL ℝ (0 : H)).comp (0 : V →L[ℝ] H)
  rw [map_zero,ContinuousLinearMap.zero_comp,ContinuousLinearMap.zero_comp,zero_add,add_zero]

/-- Conversion at a fixed time, simultaneously for every lift of the constant
and every price score. No derivative in time is required. -/
theorem exists_cirVerticalField (ξ : ℝ) (p : D) (t : ℝ) (u : V) (f : H × H)
    (hf : f.1 = 0 ∧ f.2 =ᵐ[μ] fun z => M[ξ,p] t z (1 + S[0] u z) (S[2] u z)) :
    ∃ c : B × B × B, ‖c‖ ≤ 2 * ‖cirFactorSquare ξ p‖ ∧
      ∀ W : V, (∀ᵐ z ∂μ, S[0] W z = 1) → S[2] W = 0 → ∀ L : B,
      cirPhysicalFluxPairSource hν hr j false L 0 f =
        cirPerturbedVerticalEnergyForm hν hr j false c 0 (W+u) := by
  let a := cirFactorSquare ξ p
  obtain ⟨q,d,b,hc,he⟩ := exists_cirVerticalFieldClasses hν (rate := rate) j a r[t]
  refine ⟨(q,d,b),hc,?_⟩
  intro W hW hY L
  have hw : S[0] (W+u) =ᵐ[μ] fun z => 1 + S[0] u z := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (S[0] W) (S[0] u),hW] with z hz h
    exact hz.trans (congrArg (· + S[0] u z) h)
  have hy : S[2] (W+u) = S[2] u := by rw [map_add,hY,zero_add]
  have hpair : f = (0,cirPerturbedVerticalFluxHardy hν hr j false q d b (W+u)) := by
    refine Prod.ext hf.1 (Lp.ext (hf.2.trans ?_))
    refine EventuallyEq.trans ?_ (cirPerturbedVerticalFluxHardy_ae hν hr j false q d b (W+u)).symm
    filter_upwards [he,hw,cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false] with z hz hs hp
    rw [cirVerticalCurrentValue_eq_multipliers hT ν rate ξ p t z hp,hy,hs,hz.1,hz.2.1,hz.2.2]
    dsimp only [cirFactorStateMultiplier,cirFactorGradientMultiplier,a]
    rw [add_comm, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_div_assoc _ (2 * _) 2,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hpair]
  exact cirPhysicalFluxPairSource_vertical hν hr j q d b L (W+u)

end Spatial

theorem eventually_cirVerticalFieldBudget (ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : D in 𝓝 0, 2 * ‖cirFactorSquare ξ p‖ ≤ ε := by
  have hc := (cirFactorSquare_analyticAt ξ (0 : D)).continuousAt.norm
  have hs : ‖cirFactorSquare ξ (0 : D)‖ < ε / 2 := by
    rw [cirFactorSquare_zero,norm_zero]
    exact half_pos hε
  refine (hc.eventually (gt_mem_nhds hs)).mono fun p hp => ?_
  exact (mul_comm _ _).le.trans ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp (le_of_lt hp))

variable [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "]" => cirEnergyMeasure ν rate (i : ℝ) false
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate μ[i] : Type)
local notation "B[" i "]" => (Lp ℝ ⊤ μ[i] : Type)
local notation "A[" i "," d "]" => @cirClosedEnergyGraph_component ν rate μ[i] (ι₀ i) d
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT ι₀ ι₁ n
local notation "Y[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "Z[" n "," i "," u "]" => (cirEnergyJetCoord hν hr hT false (n+1) 0 i (u).val.1).val.2
local notation "F[" n "," i "," u "]" => cirFluxJetCoord (T := T) hν hr false (n+1) (u).val.1 0 i
local notation "Q[" n "," ξ "]" => IsCIRBoundedVerticalSource hν hr hT n ξ

/-- Order-zero light observation of the full vertical source. -/
theorem IsCIRBoundedVerticalSource.lightRead {n : ℕ} {ξ : ℝ} {p : D} {x : X[n]} {U : Y[n]}
    (h : Q[n,ξ] p x U) (i : ℤ) :
    HasVerticalPairField (F[n,i,U]) fun t z =>
      M[ξ,p] t z (1 + A[i,0] (Z[n,i,x] t) z) (A[i,2] (Z[n,i,x] t) z) := by
  obtain ⟨f,_,_,hf,_,hv,_⟩ := h
  rw [hf i 0]
  exact HasVerticalPairField.of_pair (hv i 0)

/-- At almost every date the field works simultaneously for the entire
family of constant lifts and all logarithmic price scores. -/
theorem IsCIRBoundedVerticalSource.lightField {n : ℕ} {ξ : ℝ} {p : D} {x : X[n]} {U : Y[n]}
    (h : Q[n,ξ] p x U) (i : ℤ) :
    ∀ᵐ t ∂τ, ∃ z : B[i] × B[i] × B[i], ‖z‖ ≤ 2 * ‖cirFactorSquare ξ p‖ ∧
      ∀ W : V[i], (∀ᵐ y ∂μ[i], A[i,0] W y = 1) → A[i,2] W = 0 → ∀ L : B[i],
      cirPhysicalFluxPairSource hν hr (i : ℝ) false L 0 (F[n,i,U] t) =
        cirPerturbedVerticalEnergyForm hν hr (i : ℝ) false z 0 (W + Z[n,i,x] t) :=
  (IsCIRBoundedVerticalSource.lightRead hν hr hT h i).mono fun t ht =>
    exists_cirVerticalField hν hr hT (i : ℝ) ξ p t (Z[n,i,x] t) (F[n,i,U] t) ht

/-- A single neighbourhood of the origin gives the prescribed field bound
independently of the jet order, band, state, time and choice of price score. -/
theorem eventually_cirVerticalField (ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : D in 𝓝 0, ∀ {n : ℕ} {x : X[n]} {U : Y[n]}, Q[n,ξ] p x U →
      ∀ i : ℤ, ∀ᵐ t ∂τ, ∃ z : B[i] × B[i] × B[i], ‖z‖ ≤ ε ∧
      ∀ W : V[i], (∀ᵐ y ∂μ[i], A[i,0] W y = 1) → A[i,2] W = 0 → ∀ L : B[i],
      cirPhysicalFluxPairSource hν hr (i : ℝ) false L 0 (F[n,i,U] t) =
        cirPerturbedVerticalEnergyForm hν hr (i : ℝ) false z 0 (W + Z[n,i,x] t) := by
  filter_upwards [eventually_cirVerticalFieldBudget (T := T) ξ hε] with p hp
  intro n x U h i
  have ht := IsCIRBoundedVerticalSource.lightField hν hr hT (n := n) (ξ := ξ)
    (p := p) (x := x) (U := U) h i
  exact ht.mono fun _ hz => hz.elim fun z he => ⟨z,he.1.trans hp,he.2⟩

end DufetelleMath.MathematicalFinance
