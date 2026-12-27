/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenJetAction
import DufetelleMath.MathematicalFinance.CIRLightTolerance
import DufetelleMath.MathematicalFinance.CIRLocalBaseGarding

/-! Realizing the light reference actions on any selection of dates. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "BC" => BoundedContinuousFunction ℝ ℝ
local notation "P[" g "]" => cirPriceCoefficientLiftWeight hν hr j false (cirBoundedPriceCoefficient j g)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j false

private theorem measurable_light_lift (A : Θ → BC)
    (ha : Measurable (fun v : Θ × ℝ => A v.1 v.2))
    {θ : ℝ → Θ} (hθ : Measurable θ) : Field (fun t => P[A (θ t)]) := by
  refine ⟨fun r => A (θ r.1) r.2.1,?_,fun t =>
    cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae j hν hr false (A (θ t))⟩
  exact ha.comp ((hθ.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))

private theorem measurable_continuous_price_path (A : C(Θ,BC)) :
    Measurable (fun v : Θ × ℝ => A v.1 v.2) :=
  ((A.continuous.comp continuous_fst).eval continuous_snd).measurable

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

/-- The local light reference on a given price band. The selected dates
need only be measurable, so the same constants work on shifted intervals.
All five nontrivial coefficients have prescribed representatives. -/
def HasCIRFrozenBand (a : ℝ) (q c r : Θ → ℝ → ℝ) (Q C N κ β : ℝ) : Prop :=
  ∀ (T : ℝ) (θ : ℝ → Θ), Measurable θ →
    ∃ (b : ℝ → B × B × B) (L R : ℝ → B),
      HasCIRFrozenReference (T := T) hν hr ξ j false b L 0 R
        (cirLightProfileBudget a Q C) N κ (2*β) ∧
      ∀ t, ∀ᵐ z ∂μ, (b t).1 z = a ∧ (b t).2.1 z = a/2*(1+q (θ t) z.1) ∧
        (b t).2.2 z = c (θ t) z.1 ∧ L t z = cirPriceBandScore j z.1-q (θ t) z.1 ∧
        R t z = r (θ t) z.1

theorem hasCIRFrozenBand_of_profiles (a : ℝ) (q c : Θ → ℝ → ℝ)
    (D L R : C(Θ,BC)) (G : Θ → BC) {Q C κ β : ℝ}
    (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hq : ∀ t x, |q t x| ≤ Q) (hc : ∀ t x, |c t x| ≤ C)
    (hm : Measurable (fun v : Θ × ℝ => c v.1 v.2))
    (h : ∀ t, HasCIRLocalBaseGarding hν hr ξ j (BoundedContinuousFunction.const ℝ a)
      (D t) (G t) (L t) (R t) κ β ∧
      (∀ x, D t x = a/2*(1+q t x)) ∧ (∀ x, G t x = c t x) ∧
      (∀ x, L t x = cirPriceBandScore j x-q t x)) :
    HasCIRFrozenBand hν hr ξ j a q c (fun t x => R t x) Q C ‖R‖ κ β := by
  intro T θ hθ
  let A := BoundedContinuousFunction.const ℝ a
  let b := fun t => (P[A],P[D (θ t)],P[G (θ t)])
  let l := fun t => P[L (θ t)]
  let r := fun t => P[R (θ t)]
  have hl := cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae j hν hr false
  have hs (t : ℝ) := (h (θ t)).2
  have he (t : ℝ) : ∀ᵐ z ∂μ, (b t).1 z = a ∧ (b t).2.1 z = a/2*(1+q (θ t) z.1) ∧
      (b t).2.2 z = c (θ t) z.1 ∧ l t z = cirPriceBandScore j z.1-q (θ t) z.1 ∧
      r t z = R (θ t) z.1 := by
    filter_upwards [hl A,hl (D (θ t)),hl (G (θ t)),hl (L (θ t)),hl (R (θ t))]
      with z ha hd hg hL hR
    exact ⟨ha,hd.trans ((hs t).1 z.1),hg.trans ((hs t).2.1 z.1),hL.trans ((hs t).2.2 z.1),hR⟩
  have mc : Measurable (fun v : Θ × ℝ => G v.1 v.2) := by
    exact (show (fun v : Θ × ℝ => G v.1 v.2) = fun v => c v.1 v.2 from
      funext fun v => (h v.1).2.2.1 v.2).symm ▸ hm
  have mh (f : C(Θ,BC)) := measurable_light_lift hν hr j f (measurable_continuous_price_path f) hθ
  have hz : Field (0 : ℝ → B) := ⟨fun _ => 0,measurable_const,fun _ => Lp.coeFn_zero _ _ _⟩
  refine ⟨b,l,r,⟨⟨measurable_light_lift hν hr j (fun _ => A) measurable_const hθ,
    mh D,measurable_light_lift hν hr j G mc hθ⟩,mh L,hz,mh R,
    cirLightProfileBudget_nonneg _ _ _,hκ,by positivity,?_⟩,he⟩
  refine Eventually.of_forall fun t => ?_
  have hn := norm_cirLightProfile_le j a Q C (q (θ t)) (c (θ t)) (b t).1 (b t).2.1 (b t).2.2 (l t)
    (hq (θ t)) (hc (θ t)) ((he t).mono fun z hz => hz.1) ((he t).mono fun z hz => hz.2.1)
    ((he t).mono fun z hz => hz.2.2.1) ((he t).mono fun z hz => hz.2.2.2.1)
  refine ⟨hn.1,hn.2,(norm_zero : ‖(0 : B)‖ = 0).trans_le (norm_nonneg R),?_,?_⟩
  · refine cirCoefficient_norm_le_of_ae j false (norm_nonneg R) (r t) ?_
    refine (hl (R (θ t))).mono fun z hz => ?_
    exact (congrArg norm hz).trans_le (((R (θ t)).norm_coe_le_norm z.1).trans
      (ContinuousMap.norm_coe_le_norm R (θ t)))
  rw [mul_div_cancel_left₀ β (by norm_num : (2 : ℝ) ≠ 0)]
  exact (h (θ t)).1

end DufetelleMath.MathematicalFinance
