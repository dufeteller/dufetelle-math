/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCurriedFormAt
import DufetelleMath.MathematicalFinance.CIRPricingTransfer
import DufetelleMath.MathematicalFinance.CIRPricingReference
import DufetelleMath.MathematicalFinance.CIRPerturbedFormProfile

/-! Reconstruction of the profile from the physical perturbations of a market. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

/-- Name the scalar field space as a type before forming families over
the market parameter. This keeps the nested subtype out of their binders. -/
noncomputable def cirPricingFieldSpace {T : ℝ} (hT : 0 ≤ T) (s : ℕ) : Type :=
  cirUniformScalarPriceTimeSpace hT s

variable {T : ℝ} {D : Type} [iG : NormedAddCommGroup D] [iS : NormedSpace ℝ D]
    {s : ℕ} (hT : 0 < T) (hs : 2 ≤ s)
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
    [iF : IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "Θ" => Icc (0 : ℝ) T
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "Pair" => (Dir × Dir)
local notation "Factor" => (cirFactorDirections T : Type)
local notation "Param" => (Factor × Pair)
local notation "W" => (Θ → ℝ → ℝ)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Space" => cirPricingFieldSpace hT.le s
local notation "Eval" => scalarPriceRepresentative hT.le hs
local notation "obs[" w "," y "]" => (fun z : Θ × ℝ => Eval (w y) z.1 z.2)
local notation "Vert[" e "]" => ((ContinuousLinearMap.fst ℝ Factor Pair).comp e)
local notation "Joint" => IsCIRPerturbedTimeForm hT.le hs hν hr ξ 0
local notation "b₀[" a "]" => (ξ * Real.sqrt (a * rate / ν))
local notation "cl" => clampTimeInterval hT.le
local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))

noncomputable def cirPricingObservedField (z : Space) (r : Θ × ℝ) : ℝ :=
  Eval z r.1 r.2

noncomputable def cirPricingFormFamily (a : ℝ) (q r : W) (c : Path)
    (w p : D → Space) (m n : D → Pair) (e : D →L[ℝ] Param) : D → Θ → Y → Prop :=
  Joint a b₀[a] q (fun i => c i.val) r w p m n Vert[e]

private theorem form_decomposition {I E : Type} {L M N O : E → I → Y → Prop}
    {y : E} {t : I} {A : Y} (h : IsCIRFourTermForm (ν := ν) (rate := rate) 0 L M N O y t A)
    {u : V} {du : V →L[ℝ] ℝ} (he : du + A u = 0)
    {C : Prop} (k : ∀ S P Q G : Y, L y t S → M y t P → N y t Q → O y t G →
      du + (S + ((P+Q)+G)) u = 0 → C) : C := by
  refine h.elim fun S hS => hS.elim fun H hH =>
    hH.2.2.elim fun J hJ => hJ.elim fun G hG =>
    hG.2.1.elim fun P hP => hP.elim fun Q hQ => ?_
  have hsum : A = S + ((P+Q)+G) :=
    hH.1.trans (congrArg (S + ·) (hG.1.trans (congrArg (· + G) hQ.1)))
  have he' : du + (S + ((P+Q)+G)) u = 0 :=
    (congrArg (fun M : Y => du + M u) hsum.symm).trans he
  exact k S P Q G hH.2.1 hQ.2.1 hQ.2.2 hG.2.2 he'

private theorem profile_at_dates {a : ℝ} {c f g : Path} {w p : Θ × ℝ → ℝ}
    {e : Param} {F : Θ → Y → Prop}
    (hm : IsCIRMovingRatio T f g)
    (h : ∀ (i : Θ) (A : Y), F i A → ∀ u du, du + A u = 0 →
      IsCIRPerturbedEquationAt hν hr hT a ξ c w p e i (f i.val) (g i.val) u du) :
    IsCIRPerturbedFormProfile hν hr hT a ξ c w p e f g (fun t => F (cl t)) := by
  refine ⟨hm,fun t ht A hA u du he => ?_⟩
  have H := h (cl t) A hA u du he
  have hi : (cl t).val = t :=
    congrArg Subtype.val (clampTimeInterval_apply_of_mem hT.le (Ioo_subset_Icc_self ht))
  rw [hi] at H
  exact H

/-- The selected four-term form supplies the single-date equation. Only
the ratio identities and the smoothness of the reference covariance enter. -/
theorem cirPerturbedTimeForm_profile (a : ℝ) (q r : W) (c f g : Path)
    (w p : D → Space) (m n : D → Pair) (e : D →L[ℝ] Param) (y : D)
    (hm : IsCIRJointCorrectionProfile (e y) (m y) (n y))
    (hratio : IsCIRMovingRatio T f g)
    (hc : ∀ i : Θ, ContDiff ℝ 1 (c i.val))
    (hf : ∀ i : Θ, ∀ x, deriv (f i.val) x = -(cirPriceBandScore 0 x - q i x) * f i.val x)
    (hg : ∀ i : Θ, ∀ x, g i.val x = r i x * f i.val x) :
    IsCIRPerturbedFormProfile hν hr hT a ξ c (cirPricingObservedField hT hs (w y)) (cirPricingObservedField hT hs (p y)) (e y) f g
      (fun t => cirPricingFormFamily hT hs hν hr ξ a q r c w p m n e y (cl t)) := by
  refine profile_at_dates hT hν hr ξ (F := cirPricingFormFamily hT hs hν hr ξ a q r c w p m n e y)
    hratio (fun i A h u du he => ?_)
  unfold cirPricingFormFamily IsCIRPerturbedTimeForm at h
  refine form_decomposition h he (fun S P Q G hA hP hQ hG hsum => ?_)
  exact @cirFourTermGeneratorAt T s ν rate hν hr iF hT a ξ (q i) (r i) (f i.val) (g i.val) c
    (fun z => ⇑(Eval (w y) z)) (fun z => ⇑(Eval (p y) z)) (e y) (m y) (n y) i S P Q G u du (hc i)
    (contDiff_scalarPriceRepresentative hT.le hs (w y) i)
    (contDiff_scalarPriceRepresentative hT.le hs (p y) i)
    (hf i) (hg i) hm hA hP hQ hG hsum

end DufetelleMath.MathematicalFinance
