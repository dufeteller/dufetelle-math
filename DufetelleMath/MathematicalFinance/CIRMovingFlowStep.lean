/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFlowMass
import DufetelleMath.MathematicalFinance.CIRMovingPricingEvolution

/-! Generator identity from every starting date for the positive frozen evolution. -/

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

/-- The transition out of every nonnegative pivot state satisfies the
physical generator identity on the interval starting at its own date. -/
theorem cirMovingFrozenFlow_step {b : ℝ} (hj : (j:ℝ) = 0) (hb : 1 ≤ b)
    (hg : HasCIRMovingFlowGenerator hν hr j s d hT' m b)
    {F : ℝ → ℝ → Op} (h : IsPivotFormFlow S Form F) (i k : Θ) (hik : i ≤ k)
    (v : H) (hv : ∀ᵐ z ∂μe, 0 ≤ v z)
    (hp : ∀ t : Θ, i ≤ t → ∀ᵐ z ∂μe, 0 ≤ F i t v z) :
    IsCIRMovingGeneratorStep hT ν rate ξ (fun t => At[cl t]) (fun t => Ct[cl t])
      (fun t : Θ => Q[b,t]) (fun i k : Θ => F i k) i k v := by
  intro φ hφ g
  obtain ⟨w,hw,hm⟩ := exists_cirMovingGeneratorProbe hν hr (j:ℝ) hj hb φ hφ
  have he (r : ℝ) (hr' : r ∈ Ioo 0 (k.val-i.val)) (u : V)
      (hu : F i (i.val+r) v = S u) : g r = Delta[cl (i.val+r),u] w := by
    let l := cl (i.val+r)
    have hmem : i.val+r ∈ Icc 0 T :=
      ⟨add_nonneg i.2.1 hr'.1.le,(le_sub_iff_add_le'.mp hr'.2.le).trans k.2.2⟩
    have hl : l.val = i.val+r := congrArg Subtype.val (clampTimeInterval_apply_of_mem hT hmem)
    have hil : i ≤ l := show i.val ≤ l.val by rw [hl]; exact le_add_of_nonneg_right hr'.1.le
    have he' : F i l v = S u := (congrArg (fun z : ℝ => F i z v) hl).trans hu
    refine (cirMovingWeightedLaw_integral hν hr (j:ℝ) hj hb ha[l] _ (hp l hil)
      (cirPhysicalSpatialGenerator ν rate ξ At[l] Ct[l] φ)).trans ?_
    rw [hm _ _ _ _ _ (hg l u),he',show S (D l u) = Inv[l] (S u) from
      cirEnergyGraph_inverseTilt_state hν hr (j:ℝ) false (α[l]) ha[l] u]
  have H' := cirMovingFrozenFlow_test hν hr j s d hT hT' m h i k hik v w g he
  exact ⟨H'.1, (congrArg₂ (·-·)
    (cirMovingWeightedLaw_test hν hr (j:ℝ) hj hb ha[k] _ (hp k hik) φ w hw)
    (cirMovingWeightedLaw_test hν hr (j:ℝ) hj hb ha[i] _ hv φ w hw)).trans H'.2⟩

end DufetelleMath.MathematicalFinance
