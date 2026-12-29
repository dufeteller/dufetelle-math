/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFlowProbes
import DufetelleMath.MathematicalFinance.CIRMovingFlowPairing
import DufetelleMath.MathematicalFinance.CIRMovingFlowTesting
import DufetelleMath.MathematicalFinance.CIRMovingHomogeneousGenerator

/-! The homogeneous moving evolution conserves physical mass for signed data. -/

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
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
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
local notation "cl" => clampTimeInterval hT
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

/-- Generator identity on all spatial representatives of the evolution. -/
def HasCIRMovingFlowGenerator (b : ℝ) : Prop :=
  ∀ t : Θ, ∀ u : V, Gen[b,t] (D t u) (Delta[t,u])

theorem cirMovingFlow_generator {b : ℝ} (hb : 1 < b) (hj : (j:ℝ) = 0)
    (hs : ∀ t, ContDiff ℝ 1 (s t).a) (hp : ∀ t, ContDiff ℝ 1 (m t).p)
    (hq : ∀ t, Continuous (m t).q)
    (hd : ∀ t x, (d t).D x =
      (deriv (s t).a x + (s t).a x * (b * cirPriceBandScore 0 x) + (s t).a x) / 2)
    (hl : ∀ t x, (d t).score x = cirMovingMarketScore b j x)
    (hc : HasCIRMovingCovariance s d ν rate ξ) :
    HasCIRMovingFlowGenerator hν hr j s d hT' m b := by
  intro t u
  have ht := cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr (s t)
    t.2.1 (t.2.2.trans hT')
  exact cirMovingHomogeneous_generator hν hr j (s t) ξ (d t) (m t)
    hb hj (hs t) (hp t) (hq t) (hd t) (hl t) ht.1.le ht.2.2.2 (hc t) u

/-- Conservation for arbitrary signed inputs from every starting date,
with the time-dependent finite references on both sides. -/
theorem cirMovingFrozenFlow_mass {b : ℝ} (hj : (j:ℝ) = 0) (hb : 1 ≤ b)
    (hg : HasCIRMovingFlowGenerator hν hr j s d hT' m b)
    {F : ℝ → ℝ → Op} (h : IsPivotFormFlow S Form F) (i k : Θ) (hik : i ≤ k) (v : H) :
    (∫ z, F i k v z ∂Q[b,k]) = ∫ z, v z ∂Q[b,i] := by
  obtain ⟨w,hw,hm⟩ := exists_cirMovingMassProbe hν hr (j:ℝ) hj hb
  have he (r : ℝ) (_ : r ∈ Ioo 0 (k.val-i.val)) (u : V)
      (_ : F i (i.val+r) v = S u) : (0 : ℝ) = Delta[cl (i.val+r),u] w :=
    (hm _ _ _ _ _ (hg _ u)).symm
  have H' := (cirMovingFrozenFlow_test hν hr j s d hT hT' m h i k hik v w (fun _ => 0) he).2
  rw [integral_zero] at H'
  rw [cirMovingWeightedLaw_mass hν hr (j:ℝ) hj hb ha[k] _ w hw,
    cirMovingWeightedLaw_mass hν hr (j:ℝ) hj hb ha[i] _ w hw]
  exact sub_eq_zero.mp H'

end DufetelleMath.MathematicalFinance
