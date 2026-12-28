/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LpTopAnalytic
import DufetelleMath.MathematicalFinance.CIRMeasurableLocalForm

/-! The frozen price, current and covariance triple as a single variation. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local notation "Z" => (ℝ × ℝ)
variable {μ : Measure Z} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "W" => (B × B × B)

/-- Relative factors act linearly on the three current variations.
The middle component includes half the price derivative. -/
noncomputable def cirFrozenTripleVariation (b : W) (A D P : E →L[ℝ] B) : E →L[ℝ] W :=
  ((mulLpTop μ b.1).comp A).prod
    ((((mulLpTop μ b.2.1).comp A) + (1/2 : ℝ) • (mulLpTop μ b.1).comp D).prod
      ((mulLpTop μ b.2.2).comp P))

def IsCIRFrozenTriple (b u : W) (w d p : Z → ℝ) : Prop :=
  ∀ᵐ z ∂μ, u.1 z = b.1 z*(1+w z) ∧
    u.2.1 z = b.2.1 z*(1+w z)+(b.1 z/2)*d z ∧ u.2.2 z = b.2.2 z*(1+p z)

theorem isCIRFrozenTriple_of_maps (b : W) (A D P : E →L[ℝ] B) (x : E)
    (w d p : Z → ℝ) (h : ∀ᵐ z ∂μ, A x z = w z ∧ D x z = d z ∧ P x z = p z) :
    IsCIRFrozenTriple b (b + cirFrozenTripleVariation b A D P x) w d p := by
  let a := mulLpTop μ b.1 (A x)
  let l := mulLpTop μ b.2.1 (A x)
  let r := mulLpTop μ b.1 (D x)
  let c := mulLpTop μ b.2.2 (P x)
  let m := l + (1/2 : ℝ) • r
  change IsCIRFrozenTriple b (b.1+a,b.2.1+m,b.2.2+c) w d p
  unfold IsCIRFrozenTriple
  filter_upwards [h,Lp.coeFn_add b.1 a,Lp.coeFn_add b.2.1 m,Lp.coeFn_add b.2.2 c,
    Lp.coeFn_add l ((1/2 : ℝ) • r),Lp.coeFn_smul (1/2 : ℝ) r,
    mulLpTop_ae μ b.1 (A x),mulLpTop_ae μ b.2.1 (A x),mulLpTop_ae μ b.1 (D x),
    mulLpTop_ae μ b.2.2 (P x)] with z hz ha hm hc hl hr h₁ h₂ h₃ h₄
  refine ⟨ha.trans ?_,hm.trans ?_,hc.trans ?_⟩
  · change b.1 z+a z = _
    rw [show a z = _ from h₁,hz.1,mul_add,mul_one]
  · change b.2.1 z+m z = _
    have he : m z = b.2.1 z*A x z+(1/2 : ℝ)*(b.1 z*D x z) :=
      hl.trans (congrArg₂ (· + ·) h₂ (hr.trans (congrArg ((1/2 : ℝ) * ·) h₃)))
    rw [he,hz.1,hz.2.1]
    ring
  · change b.2.2 z+c z = _
    rw [show c z = _ from h₄,hz.2.2,mul_add,mul_one]

variable {ν rate : ℝ} (j : ℝ) (heavy : Bool)
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "R" => (Lp ℝ ⊤ μe : Type)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j heavy

def HasCIRMeasurableTriple (b : ℝ → R × R × R) : Prop :=
  Field (fun t => (b t).1) ∧ Field (fun t => (b t).2.1) ∧ Field (fun t => (b t).2.2)

theorem HasCIRMeasurableTriple.freeze {b u : ℝ → R × R × R}
    (h : HasCIRMeasurableTriple j heavy b) (w d p : ℝ × Z → ℝ)
    (hw : Measurable w) (hd : Measurable d) (hp : Measurable p)
    (he : ∀ t, IsCIRFrozenTriple (b t) (u t)
      (fun z => w (t,z)) (fun z => d (t,z)) (fun z => p (t,z))) :
    HasCIRMeasurableTriple j heavy u := by
  obtain ⟨a,ha,ea⟩ := h.1
  obtain ⟨l,hl,el⟩ := h.2.1
  obtain ⟨c,hc,ec⟩ := h.2.2
  refine ⟨⟨fun r => a r*(1+w r),ha.mul (measurable_const.add hw),fun t => ?_⟩,
    ⟨fun r => l r*(1+w r)+(a r/2)*d r,
      (hl.mul (measurable_const.add hw)).add ((ha.div_const 2).mul hd),fun t => ?_⟩,
    ⟨fun r => c r*(1+p r),hc.mul (measurable_const.add hp),fun t => ?_⟩⟩
  · filter_upwards [he t,ea t] with z hz ht
    exact hz.1.trans (congrArg (· * (1+w (t,z))) ht)
  · filter_upwards [he t,ea t,el t] with z hz ht hs
    rw [hz.2.1,ht,hs]
  · filter_upwards [he t,ec t] with z hz ht
    exact hz.2.2.trans (congrArg (· * (1+p (t,z))) ht)

end DufetelleMath.MathematicalFinance
