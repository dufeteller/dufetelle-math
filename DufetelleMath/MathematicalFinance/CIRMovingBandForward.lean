/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingBandGenerator
import DufetelleMath.MathematicalFinance.CIRProbabilityReference
import DufetelleMath.MathematicalFinance.CIRPivotMassBalance
import DufetelleMath.MathematicalFinance.CIRPhysicalProbability

/-! From the physical generator on band zero to unit mass and the forward equation with the stationary reference. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "M" => (Lp ℝ ⊤ μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "Θ" => Icc (0:ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G" => zeroTraceTimeGraph (μ:=τ) (hilbertPivotMass S) 0
local notation "Q[" b "]" => cirStationaryPriceDensity b
local notation "F[" b "]" => cirStationaryMassPriceProfile b

variable (hT : 0 < T)
local notation "Tr[" g "]" => zeroTracePivotTrace hT.le S g

/-- The probability statement includes the exact initial trace. -/
def IsCIRMovingProbabilityForward (hT : 0 < T) (ν rate ξ b : ℝ)
    (A C : ℝ → ℝ → ℝ) (ρ : Θ → Measure (ℝ × ℝ)) : Prop :=
  IsCIRPhysicalForwardEquation hT ν rate ξ A C ρ ∧
  ρ ⟨0,le_rfl,hT.le⟩ = cirPriceGammaLaw ν rate Q[b] ∧
  ∀ t, IsProbabilityMeasure (ρ t)

open InnerProductSpace
private theorem mass_zero_of_pairing {μ : Measure (ℝ × ℝ)}
    (u v : Lp ℝ 2 μ) (a : ℝ) (hv : ∀ᵐ z ∂μ, v z = 0)
    (he : ⟪u,v⟫_ℝ = -a) : a = 0 := by
  have eq : v = 0 := by
    apply Lp.ext
    filter_upwards [hv,Lp.coeFn_zero ℝ 2 μ] with z h h'
    exact h.trans h'.symm
  rw [eq,inner_zero_right] at he
  exact neg_eq_zero.mp he.symm

private theorem mass_constant_pairing (a c r : ℝ) (ha : a = 0) :
    HasDerivAt (fun _ : ℝ => c) (-a) r := by
  rw [ha,neg_zero]
  exact hasDerivAt_const _ _

section
variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]
local notation "μ₀" => cirEnergyMeasure ν rate 0 false
local notation "V₀" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "S₀" => cirClosedEnergyGraph_component ν rate μ₀ 0
local notation "G₀" => zeroTraceTimeGraph (μ:=τ) (hilbertPivotMass S₀) 0
local notation "T₀[" g "]" => zeroTracePivotTrace hT.le S₀ g

/-- The stationary mass test has zero time derivative and the physical
flux vanishes when paired with its corrected gradient. -/
theorem cirMovingBand_mass {b : ℝ} (hb : 1 < b) (ξ : ℝ) (A C : ℝ → ℝ → ℝ)
    (U : V₀) (g : G₀) (hg : ∀ t : Θ, ∀ᵐ z ∂μ₀, 0 ≤ 1 + T₀[g] t z)
    (he : ∀ᵐ t ∂τ, IsCIRGeneratorEquationAt hν hr ξ (A t) (C t) F[b] (fun _ => 0)
      (U + g.val.1 t) (g.val.2 t)) (t : Θ) :
    IsProbabilityMeasure ((cirPriceGammaLaw ν rate Q[b]).withDensity
      (fun z => ENNReal.ofReal (1 + T₀[g] t z))) := by
  have bound := exists_cirStationaryMassPriceProfile_bound hb.le
  have hx := exists_cirMassTestCurve hν hr hT.le (fun _ => F[b])
    (fun _ _ => contDiff_cirStationaryMassPriceProfile b) (B:=bound.choose)
    (fun _ _ => bound.choose_spec.2) (fun _ => continuousOn_const) (fun _ => continuousOn_const)
  let w := hx.choose 0
  have hw := hx.choose_spec.2 0 ⟨le_rfl,hT.le⟩
  have hz : ∀ᵐ r ∂τ, g.val.2 r w = 0 := by
    refine he.mono fun r hr' => ?_
    have e := IsCIRGeneratorEquationAt.mass hν hr hr' w hw.1 hw.2.1 hw.2.2
    exact mass_zero_of_pairing _ _ _ e.choose_spec.1 e.choose_spec.2
  have hp := isCIRProbabilityReference_stationary hν hr hb.le
  let _ : IsProbabilityMeasure
      ((volume.withDensity (ENNReal.ofReal ∘ Q[b])).prod (ProbabilityTheory.gammaMeasure ν rate)) := hp.2.2
  refine isProbabilityMeasure_cirRelativeLaw hν hr 0 Q[b] hp.1 hp.2.1 (S₀ w)
    (T₀[g] t) hw.1 (hg t) ?_
  refine zeroTracePivotTrace_conserved hT S₀ g (fun _ => w) continuousOn_const (K:=0)
    (fun _ _ _ _ => by rw [sub_self,norm_zero,zero_mul]) ?_ t
  filter_upwards [hz] with r hr'
  exact mass_constant_pairing _ _ _ hr'
end

/-- All compactly supported smooth tests are allowed, including those
meeting the factor boundary. The represented measure uses the positive
part of the actual total trace. -/
def HasCIRMovingBandForward : Prop :=
  ∀ (_hj : j = 0) {b : ℝ} (_hb : 1 < b)
    (ξ : ℝ) (A C : ℝ → ℝ → ℝ) (U : V) (_hu : ∀ᵐ z ∂μe, S U z = 1)
    (g : G) (_hg : ∀ t : Θ, ∀ᵐ z ∂μe, 0 ≤ 1 + Tr[g] t z)
    (_he : ∀ᵐ t ∂τ, IsCIRMovingBandGenerator hν hr j ξ (A t) (C t) F[b]
      (U + g.val.1 t) (g.val.2 t)),
    IsCIRMovingProbabilityForward hT ν rate ξ b A C (fun t =>
      (cirPriceGammaLaw ν rate Q[b]).withDensity (fun z => ENNReal.ofReal (1 + Tr[g] t z)))

theorem cirMovingBandGenerator_forward : HasCIRMovingBandForward hν hr j hT := by
  intro hj b hb ξ A C U hu g hg he
  subst j
  have bound := exists_cirStationaryMassPriceProfile_bound hb.le
  have hf : IsCIRMovingRatio T (fun _ => F[b]) (fun _ _ => 0) := by
    refine ⟨fun _ _ => contDiff_cirStationaryMassPriceProfile b,fun _ => continuousOn_const,
      fun _ => continuousOn_const,fun t _ x => hasDerivAt_const t (F[b] x),
      bound.choose,0,fun _ _ => bound.choose_spec.2,fun _ _ _ => ?_⟩
    exact (norm_zero : ‖(0:ℝ)‖ = 0).le
  have he' : ∀ᵐ t ∂τ, IsCIRGeneratorEquationAt hν hr ξ (A t) (C t) F[b] (fun _ => 0)
      (U + g.val.1 t) (g.val.2 t) :=
    he.mono fun t h => cirMovingBandGenerator_zero hν hr ξ _ _ _ _ _ h
  have hp := isCIRProbabilityReference_stationary hν hr hb.le
  refine ⟨cirGeneratorEquation_forward hν hr hT ξ A C (fun _ => Q[b]) _ _ hf U hu g _
    (fun t => ⟨hp,fun _ => rfl,hg t,rfl⟩) he',?_,cirMovingBand_mass hν hr hT hb ξ A C U g hg he'⟩
  exact cirPriceGammaLaw_zeroPerturbation hν hr 0 Q[b] hp.1 _ (zeroTracePivotTrace_spec hT.le _ g).1

end DufetelleMath.MathematicalFinance
