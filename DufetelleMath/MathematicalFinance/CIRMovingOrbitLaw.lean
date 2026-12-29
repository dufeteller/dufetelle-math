/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFlowOrbit
import DufetelleMath.MathematicalFinance.CIRMovingOrbitDensity
import DufetelleMath.MathematicalFinance.CIRMovingFlowPricing
import DufetelleMath.MathematicalFinance.CIRMovingCentralEvolution

/-! Identify the transition kernels and path law of the signed forward orbit. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate a₀ a₁ r B ξ T ε : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 < T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
  (m : Icc (0:ℝ) T → CIRMovingIncrementAt ε)
local notation "Θ" => Icc (0:ℝ) T
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "α[" t "]" => R-L*((t):ℝ)
local notation "I[" t "]" => cirMovingCurrentIncrement hν hr j false (s t) ξ (d t) (α[t]) (m t)
local notation "A[" t "]" => cirMovingFrozenForm hν hr j false (s t) ξ (d t) (α[t]) (m t)
local notation "U[" t "]" => cirMovingPriceCorrection hν hr (j:ℝ) false (d t)
local notation "cl" => clampTimeInterval hT.le
local notation "Form" => (fun t : ℝ => A[cl t])
local notation "Op" => (H →L[ℝ] H)
local notation "D" => cirMovingTestPath hν hr j s hT'
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) false
local notation "Pot" => ((L/2) • P)
local notation "pr" => projIcc 0 T hT
local notation "Delta[" t "," u "]" => ((-A[t] u + Pot u).comp (D t))
local notation "ha[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr (s t)
  (t).2.1 ((t).2.2.trans hT')).1.le
local notation "Q[" b "," t "]" => cirMovingWeightedLaw ν rate b (α[t])
local notation "At[" t "]" => (fun x => (s t).a x * (1+(m t).p x))
local notation "Ct[" t "]" => (fun x => (d t).c x * (1+(m t).q x))
local notation "Gen[" b "," t "]" => IsCIRMovingBandGenerator hν hr (j:ℝ) ξ
  At[t] Ct[t] (cirStationaryMassPriceProfile b)
local notation "Inv[" t "]" => cirPivotInverseTilt hν (rate:=rate) (j:ℝ) false (α[t]) ha[t]
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "J" => hilbertPivotMass S
local notation "G" => zeroTraceTimeGraph (μ:=τ) J 0
local notation "hb[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr
  (s t) (t).2.1 ((t).2.2.trans hT')).2.2.2
local notation "Frozen[" t "]" => IsCIRMovingFrozenBalance (ξ:=ξ) hν hr j false
  (s t) (d t) (m t) (t:ℝ) hb[t]
local notation "p[" h "]" => cirMovingReferenceOrbit hν hr (j:ℝ) false h L
local notation "tr[" g "]" => zeroTracePivotTrace hT.le S g
open ProbabilityTheory DufetelleMath.MeasureTheory
local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "ev" => (fun w : Traj => (w : Θ → State))
local notation "start" => (⟨0,le_rfl,hT.le⟩ : Θ)
local notation "At₀" => (fun t => At[cl t])
local notation "Ct₀" => (fun t => Ct[cl t])
local notation "QT[" b "]" => (fun t : Θ => Q[b,t])
local notation "Law[" b "," g "]" => (fun t : Θ =>
  (cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)).withDensity
    (fun z => ENNReal.ofReal (1 + Inv[t] (tr[g] t) z)))

/-- The clamped pricing evolution has a continuous realization with the
prescribed marginals and the physical frozen coefficients. -/
def IsCIRMovingRealizedFlow (b : ℝ) (a ρ : State → ℝ)
    (M : Θ → Measure State) (F : ℝ → ℝ → Op) : Prop :=
  IsPivotFormFlow S Form F ∧
  ∃ (K : Θ → Θ → Kernel State State) (W : Measure Traj),
    IsL2KernelFlow QT[b] (fun i k : Θ => F i k) K ∧ HasTransitionLaw M K (W.map ev) ∧
    (∀ t, W.map (fun w => w t) = M t) ∧ IsCIRInteriorLaw hT.le ξ ν rate At₀ Ct₀ W ∧
    IsCIRFrozenLaw hT ν rate ξ At₀ Ct₀ a ρ (M start) W

/-- Identify the analytic solution's signed trace with one orbit and
realize all its pricing transitions on the very same path law. -/
def HasCIRMovingFrozenRealization : Prop :=
  ∀ {b : ℝ}, (j:ℝ) = 0 → 1 ≤ b → 0 < ξ → IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε →
    HasCIRMovingFlowGenerator hν hr j s d hT' m b →
    ∀ {a ρ : State → ℝ}, IsCIRFrozenField ν rate ξ At₀ Ct₀ a ρ →
    ∀ {F : ℝ → ℝ → Op}, IsPivotFormFlow S Form F → ∀ g : G,
    (∀ᵐ t ∂τ, Frozen[cl t] (g.val.1 t) (g.val.2 t)) → HasCIRSpaceTimeLaw Law[b,g] →
    IsCIRMovingRealizedFlow (ξ:=ξ) hν hr j s d hT m b a ρ Law[b,g] F

theorem cirMovingFrozenFlow_realized :
    HasCIRMovingFrozenRealization hν hr j s d hT hT' m := by
  intro b hj hb hξ ht hg a ρ hf F h g he hm
  have ha₀ : R ≤ rate/4 := (cirMovingPrincipalRadius_range hν hr (s start).positive
    (((s start).bounds 0).1.trans ((s start).bounds 0).2) (s start).gap).2.le
  have hL : 0 < L := (cirMovingCommonSpeed_bounds hν hr).1
  have hc (t : ℝ) (ht : 0 ≤ t) : S (p[ha₀] t) =ᵐ[μe] fun z => Real.exp ((R-L*t)*z.2/2) := by
    rw [cirMovingReferenceOrbit_eq hν hr (j:ℝ) false ha₀ hL.le ht]
    exact cirMovingReferenceGraph_state hν hr (j:ℝ) false _
  have h₀ : ∀ᵐ z ∂μe, 0 ≤ S (p[ha₀] 0) z :=
    (hc 0 le_rfl).mono fun _ hz => (Real.exp_nonneg _).trans_eq hz.symm
  have hp := cirMovingFrozenFlow_pricing hν hr j s d hT.le hT' m hj hb hξ ht hg h
  refine ⟨h,cirMovingWeighted_centralRealization hν hr (j:ℝ) hT hj hξ hb hf
    (fun t : Θ => α[t]) (fun t => ha[t]) hp hm (S (p[ha₀] 0)) h₀ ?_⟩
  intro t
  have hor := cirMovingFrozenFlow_orbit hν hr j s d hT.le hT' m ha₀ h g he t
  exact (cirMovingOrbit_density hν hr (j:ℝ) hj hb ha[t] (S (p[ha₀] t))
    (tr[g] t) (hc t t.2.1)).trans
    (congrArg (fun v : H => (cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)).withDensity
      (fun z => ENNReal.ofReal (Inv[t] v z))) hor.symm)

end DufetelleMath.MathematicalFinance
