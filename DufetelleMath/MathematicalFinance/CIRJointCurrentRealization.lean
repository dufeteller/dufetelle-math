/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCurrentRepresentatives
import DufetelleMath.MathematicalFinance.CIRJointFluxValue
import DufetelleMath.MathematicalFinance.CIRJointIncrementClasses

/-! Uniform smallness of the horizontal and mixed increments of the full current. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
open private smooth_price_slices from DufetelleMath.MathematicalFinance.CIRJointVarianceJet

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ}

local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "Pos" => {z : ℝ × ℝ | 0 < z.2}
local notation "L[" dx "," snd "]" => @cirJointPairMultiplier T hT s dx snd

theorem cirJointMultiplier_measurable (dx : Bool) (p : Dir) (t : Icc (0:ℝ) T) :
    Measurable (cirJointMultiplier dx p t) := by
  cases dx with
  | false => exact cirJointVarianceValue_measurable p t
  | true =>
    have ho : IsOpen Pos := isOpen_lt continuous_const continuous_snd
    have hc : ContinuousOn (cirJointMultiplier true p t) Pos := by
      refine (smooth_price_slices (cirJointVarianceValue_smooth p t) 1).continuousOn.congr
        fun z hz => ?_
      simp only [iteratedDeriv_one]
      exact cirJointMultiplier_derivative p t z.1 z.2 hz
    refine measurable_of_restrict_of_restrict_compl ho.measurableSet
      hc.domRestrict.measurable ?_
    have h : (Pos)ᶜ.domRestrict (cirJointMultiplier true p t) = fun _ => 0 :=
      funext fun z => p.property.2.2.2 (0 : Fin (s+1)).succ t z.val (le_of_not_gt z.prop)
    rw [h]
    exact measurable_const

theorem cirJointPairMultiplier_bound (dx second : Bool) (p : Dir × Dir) (t : ℝ) (z : ℝ × ℝ) :
    |L[dx,second] p t z| ≤ ‖p‖ := by
  have hb (f : Dir) : |cirJointMultiplier dx f (projIcc 0 T hT t) z| ≤ ‖f‖ :=
    lp.norm_apply_le_norm ENNReal.top_ne_zero f.val
      (if dx then (0 : Fin (s+1)).succ else 0,projIcc 0 T hT t,z)
  cases second with
  | false => exact (hb p.1).trans (norm_fst_le p)
  | true => exact (hb p.2).trans (norm_snd_le p)

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "P" => (ℝ → ℝ)
local notation "J" => cirLocalDivergencePair hν hr j

/-- Only the L∞ size of the direction is used, including the first horizontal derivative. -/
theorem IsCIRJointCurrent.realize {a M δ : ℝ} {q c d w w' p p' v v' r r' : P}
    (m : Dir × Dir) (t : ℝ) (u : V) (f : H × H)
    (hf : IsCIRJointCurrent (ν := ν) (rate := rate) j a q c d v v' r r'
      (L[false,false] m t) (L[true,false] m t) (L[false,true] m t) (L[true,true] m t) u f)
    (hv : v =ᵐ[volume] w) (hv' : v' =ᵐ[volume] w')
    (hr₀ : r =ᵐ[volume] p) (hr' : r' =ᵐ[volume] p')
    (mq : Measurable q) (mc : Measurable c) (md : Measurable d)
    (mw : Measurable w) (mw' : Measurable w') (mp : Measurable p) (mp' : Measurable p')
    (ha : |a| ≤ M)
    (hM : ∀ x, |a/2*(1+q x)| ≤ M ∧ |c x| ≤ M ∧ |d x| ≤ M ∧
      |w x| ≤ M ∧ |w' x| ≤ M ∧ |p x| ≤ M ∧ |p' x| ≤ M)
    (hm : ‖m‖ ≤ δ) :
    ∃ A B₀ C D₀ : B, ‖A‖ ≤ 3*M^2*δ ∧ ‖B₀‖ ≤ 3*M^2*δ ∧
      ‖C‖ ≤ 3*M^2*δ ∧ ‖D₀‖ ≤ 3*M^2*δ ∧ f = J A B₀ C D₀ u := by
  have h (dx snd) : Measurable (L[dx,snd] m t) :=
    cirJointMultiplier_measurable dx _ _
  have hb (dx snd z) := (cirJointPairMultiplier_bound hT dx snd m t z).trans hm
  obtain ⟨A,B₀,C,D₀,hA,hB,hC,hD,hI⟩ :=
    exists_cirJointIncrementClasses (ν := ν) (rate := rate) j mq mc md mw mw' mp mp'
      (h false false) (h true false) (h false true) (h true true) ha hM
      (fun z => ⟨hb _ _ z,hb _ _ z,hb _ _ z,hb _ _ z⟩)
  refine ⟨A,B₀,C,D₀,hA,hB,hC,hD,IsCIRJointCurrent.eq_pair hν hr j f A B₀ C D₀ hf ?_⟩
  filter_upwards [hI,cirEnergyMeasure_ae_of_price ν rate j false hv,
    cirEnergyMeasure_ae_of_price ν rate j false hv',
    cirEnergyMeasure_ae_of_price ν rate j false hr₀,
    cirEnergyMeasure_ae_of_price ν rate j false hr'] with z hz h₁ h₂ h₃ h₄
  rwa [h₁,h₂,h₃,h₄]

end DufetelleMath.MathematicalFinance
