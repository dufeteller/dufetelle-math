/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFullCenterLight
import DufetelleMath.MathematicalFinance.CIRMovingFullCenterHeavy
import DufetelleMath.MathematicalFinance.CIRMovingFullTwoWeightInverse

/-! Center independence for general light and heavy loads on the full time graphs. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B T ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℤ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) true)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d e : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "ν₀" => lt_trans zero_lt_one hν
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
local notation "μ[" i "," b "]" => cirEnergyMeasure ν rate (i:ℝ) b
local notation "V[" i "," b "]" => (cirClosedEnergyGraph ν rate (μ[i,b]) : Type)
local notation "J[" i "," b "]" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate (μ[i,b]) 0)
local notation "G[" i "," b "]" => (zeroTraceTimeGraph (μ := τ) (J[i,b]) 0 : Type)
local notation "Y[" i "," b "]" => (Lp ((V[i,b]) →L[ℝ] ℝ) 2 τ)
local notation "P[" b "]" => cirClosedEnergyGraph_changeCenter ν₀ hr (j:ℝ) (k:ℝ) b
local notation "Q[" b "]" => cirEnergyGraph_changeCenterTestAdjoint hν hr (j:ℝ) (k:ℝ) b
local notation "D[" b "]" => cirEnergyGraph_changeCenterDual hν hr (j:ℝ) (k:ℝ) b
local notation "Z[" b "]" => cirZeroTraceTimeGraph_changeCenter (T := T) hν hr j k b
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "A[" i "," d "]" => cirMovingLightLocalPath hν hr i s d (ξ := ξ)
local notation "U[" i "," d "]" => cirMovingFreeLightForm hν hr i s d hT'
local notation "F[" i "," d "]" => cirMovingFullLightRank hν hr i s d hT'
local notation "A₁[" i "," d "]" => cirMovingHeavyForm hν hr i s d hT'
local notation "F₁[" i "," d "]" => cirMovingFullRankPath hν hr i s d hT' true
local notation "Sol[" i "," d "]" => IsCIRMovingFullLightSolution hν hr i s d hT hT'
local notation "Src[" i "]" => IsCIRMovingCenteredLoad hν hr i s hT hT'
local notation "Hvy[" i "," d "]" => IsForcedOrbitSolution hT (J[i,true]) (A₁[i,d]) (F₁[i,d])

/-- For sources related by the test adjoint in each weight, any two
centered solution pairs agree as zero-trace time graphs. This compares
the states, both weak spatial derivatives and the dual time derivatives. -/
def HasCIRMovingFullCenterAgreement : Prop :=
  ∀ (f : Y[j,false]) (g : Y[j,true]) (f' : Y[k,false]) (g' : Y[k,true])
    (u : G[j,false]) (v : G[j,true]) (u' : G[k,false]) (v' : G[k,true]),
    f' = (D[false]).compLpL 2 τ f → g' = (D[true]).compLpL 2 τ g →
    Sol[j,d] f u → Hvy[j,d] g u.val.1 v → Sol[k,e] f' u' → Hvy[k,e] g' u'.val.1 v' →
    u' = Z[false] u ∧ v' = Z[true] v

theorem cirMovingFullCenterAgreement (p : CIRMovingScalarData k s e)
    (hc : HasCIRMovingCovariance s e ν rate ξ) (hξ : 0 < ξ) (he : HasCIRMovingPricePath s e)
    (hd : ∀ t, CIRMovingRelatedDrifts j k (d t) (e t)) :
    HasCIRMovingFullCenterAgreement hν hr j k s d e hT hT' := by
  intro f g f' g' u v u' v' hf hg hu hv hu' hv'
  have hu₀ := cirMovingFullLightTransport hν hr j k s d e hT hT' hd f f' u hf hu
  have hv₀ := cirMovingFullHeavyTransport hν hr j k s d e hT hT' hd g g' u v hg hv
  have hex := exists_cirMovingFullLightInverse hν hr k s e hT hT' p hξ he hc
  have heq := (Classical.choose_spec hex).1 f'
  have h₀ : u' = Z[false] u :=
    ((heq u').mp hu').trans ((heq _).mp hu₀).symm
  refine ⟨h₀,?_⟩
  have her := exists_cirMovingFullHeavyForcedInverse hν hr k s e hT hT' hξ he
  let M := Classical.choose her
  have hm := (Classical.choose_spec her).1
  have h₁ := (hm g' u'.val.1 v').mp hv'
  have h₂ := (hm g' (Z[false] u).val.1 (Z[true] v)).mp hv₀
  exact h₁.trans ((congrArg (fun z : G[k,false] => M (g',z.val.1)) h₀).trans h₂.symm)

end DufetelleMath.MathematicalFinance
