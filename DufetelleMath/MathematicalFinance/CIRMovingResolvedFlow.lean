/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingOrbitLaw
import DufetelleMath.MathematicalFinance.CIRMovingResolvedForward

/-! A common conservative realization for the resolved physical graph. -/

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
variable {ν rate T a₀ a₁ r B ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) false)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r) (d : Icc (0:ℝ) T → CIRMovingDriftAt B)
  (hT : 0 < T) (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT.le
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "J" => hilbertPivotMass S
local notation "G" => zeroTraceTimeGraph (μ:=τ) J 0
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) false
local notation "A" => cirMovingLightDiagonal hν hr j s d hT'
local notation "D" => cirMovingFluxPath (a₀:=a₀) (a₁:=a₁) (r:=r) (ξ:=ξ) hν hr j false d
local notation "Dev" => cirMovingPhysicalDeviation hν hr j s hT'
local notation "hb[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr
  (s t) (t).2.1 ((t).2.2.trans hT')).2.2.2
local notation "Bal[" t "]" => IsCIRMovingRankBalance hν hr j (s t) ξ (d t) (t:ℝ) hb[t]

variable {ε : ℝ} (m : Icc (0:ℝ) T → CIRMovingIncrementAt ε)
local notation "π[" t "]" => clampTimeInterval hT.le t
local notation "Frozen[" t "]" => IsCIRMovingFrozenBalance (ξ:=ξ) hν hr j false
  (s t) (d t) (m t) (t:ℝ) hb[t]

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
local notation "Graph" => cirEnergyJetGraph (ν:=ν) (rate:=rate) hT.le false j
local notation "Tr" => cirJetTrace (ν:=ν) (rate:=rate) hT.le false j
local notation "Flux" => (Lp (H × H) 2 τ)
local notation "Eqn" => CIRPhysicalJetEquation ν rate (j:ℝ) T

local notation "ha[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr (s t)
  (t).2.1 ((t).2.2.trans hT')).1.le
local notation "D₀[" t "]" => cirPivotInverseTilt hν (rate:=rate) (j:ℝ) false (R-L*(t:ℝ)) ha[t]
local notation "Law[" b "," u "]" => (fun t : Θ =>
  (cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)).withDensity
    (fun z => ENNReal.ofReal (1 + D₀[t] ((u).val.1 t) z)))
local notation "Pos" => IsCIRMovingGraphPositive (a₀:=a₀) (a₁:=a₁) (r:=r)
  (B:=B) (ξ:=ξ) hν hr j hT.le
local notation "q[" b "]" => (fun x => b * cirPriceBandScore 0 x)
local notation "Decomp[" b "]" => HasCIRMovingLightDecomposition hν hr j s d hT.le hT' m q[b]

local notation "Op" => (H →L[ℝ] H)
local notation "At₀" => (fun t x => (s (π[t])).a x * (1+(m (π[t])).p x))
local notation "Ct₀" => (fun t x => (d (π[t])).c x * (1+(m (π[t])).q x))
local notation "Realized[" b "," a "," ρ "," u "]" => IsCIRMovingRealizedFlow (ξ:=ξ)
  hν hr j s d hT m b a ρ Law[b,u]

/-- Every solution of the light graph equation with the prescribed
flux decomposition and positive total trace has a common path law. -/
def HasCIRMovingResolvedFlow (b : ℝ) (E : Eqn) : Prop :=
  ∀ (u : Graph) (f : Flux), (∃ g : G, u = Tr g ∧ E.light g = E.raw f) →
    Decomp[b] u f → Pos u → ∀ a ρ : ℝ × ℝ → ℝ, IsCIRFrozenField ν rate ξ At₀ Ct₀ a ρ →
    ∃ F : ℝ → ℝ → Op, Realized[b,a,ρ,u] F

theorem cirMovingResolved_flow {b N : ℝ} (hb : 1 < b) (hj : (j:ℝ) = 0)
    (hs : ∀ t, ContDiff ℝ 1 (s t).a)
    (hd : ∀ t x, (d t).D x = (deriv (s t).a x + (s t).a x * q[b] x + (s t).a x) / 2)
    (hl : ∀ t x, (d t).score x = cirMovingMarketScore b j x)
    (hc : HasCIRMovingCovariance s d ν rate ξ)
    (hp : ∀ t, ContDiff ℝ 1 (m t).p) (hq : ∀ t, ContDiff ℝ 1 (m t).q)
    (hm : ∀ t x, |deriv (m t).q x| ≤ N)
    (hξ : 0 < ξ) (ht : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε)
    (hsd : HasCIRMovingPricePath s d) (hi : HasCIRMovingIncrementPath m)
    {E : Eqn} (h : IsCIRMovingJetEquation hν hr j s d hT.le hT' E) :
    HasCIRMovingResolvedFlow hν hr j s d hT hT' m b E := by
  intro u f hu hf hn a ρ hfield
  let g : G := hu.choose
  have he : u = Tr g := hu.choose_spec.1
  have hdec : Decomp[b] (Tr g) f := (congrArg (fun z : Graph => Decomp[b] z f) he).mp hf
  have hQ (x : ℝ) : |q[b] x| ≤ |b| := by
    change |b * cirPriceBandScore 0 x| ≤ _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_cirPriceBandScore_le 0 x)
  have hc' : Continuous q[b] := (contDiff_cirPriceBandScore 0).continuous.const_mul b
  have ha := cirMovingGraphBalance_ae hν hr j s d hT.le hT' h g f hu.choose_spec.2
  have hg := cirMovingGraph_freeze hν hr j s d hT.le hT' m q[b] hc hq hc' hl hQ hm g f hdec ha
  have hw := (cirMovingResolved_forward hν hr j s d hT hT' m hb hj hs hd hl hc hp hq hm h
    u f hu hf hn).1
  have hw' : HasCIRSpaceTimeLaw Law[b,Tr g] :=
    (congrArg (fun z : Graph => HasCIRSpaceTimeLaw Law[b,z]) he).mp hw
  have hgen := cirMovingFlow_generator hν hr j s d hT' m hb hj hs hp
    (fun t => (hq t).continuous) hd hl hc
  have hF := exists_cirMovingFrozenFlow hν hr j s d hT.le hT' m hξ ht hsd hi
  let F := hF.choose
  refine ⟨F,(congrArg (fun z : Graph => Realized[b,a,ρ,z] F) he).mpr ?_⟩
  exact cirMovingFrozenFlow_realized hν hr j s d hT hT' m hj hb.le hξ ht
    hgen hfield hF.choose_spec g hg hw'

end DufetelleMath.MathematicalFinance
