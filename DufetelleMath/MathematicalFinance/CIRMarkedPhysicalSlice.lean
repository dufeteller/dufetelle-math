/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCalibratedPhysicalSlice
import DufetelleMath.MathematicalFinance.CIRMarkedPhysicalFiber
import DufetelleMath.MathematicalFinance.CIRObservedPerturbedState

/-! Exact projection with a joint price and factor variance perturbation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j a : ℝ)

local notation "Θ" => Icc (0 : ℝ) T
local notation "U" => (Θ × ℝ)
local notation "Z" => (ℝ × ℝ)
local notation "γ" => gammaMeasure ν rate
local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "P[" p "]" => volume.withDensity (ENNReal.ofReal ∘ p)

/-- The factor perturbation multiplies the full scalar leverage variance. -/
noncomputable def cirMarkedPriceVariance (ν rate a : ℝ) (w : U → ℝ)
    (e : Θ → Z → ℝ) (t : Θ) (z : Z) :=
  cirMarketPriceVariance ν rate a w (t,z.1) z.2 * (1 + e t z)

/-- The price marginal is the perturbed one. The projected instantaneous
variance agrees with the target under that very marginal. -/
def IsCIRMarkedPhysicalSlice (ν rate a : ℝ) (p : ℝ → ℝ) (h m w : U → ℝ) (e : Θ → Z → ℝ)
    (t : Θ) (ρ : Measure Z) : Prop :=
  ρ.map Prod.fst = (P[p]).withDensity (fun x => ENNReal.ofReal (1+m (t,x))) ∧
  ∀ (φ : ℝ → ℝ) (B : ℝ), Measurable φ → (∀ x, |φ x| ≤ B) →
    (∫ z, φ z.1 * cirMarkedPriceVariance ν rate a w e t z ∂ρ) =
      ∫ z, φ z.1 * (a * (1 + h (t,z.1))) ∂ρ

include hν hr in
theorem isCIRMarkedPhysicalSlice_of_moments (p : ℝ → ℝ)
    (hp : IsCIRProbabilityReference ν rate p) (t : Θ) (h m k l w y : U → ℝ)
    (he : IsCIRMarkedCalibration h m k l w y) (hh : Measurable (fun x => h (t,x)))
    {B : ℝ} (hhb : ∀ x, |h (t,x)| ≤ B) (e : Θ → Z → ℝ)
    (hem : Measurable (e t)) {C : ℝ} (heb : ∀ z, |e t z| ≤ C)
    (u : Lp ℝ 2 μ₀) (hu : ∀ᵐ z ∂μ₀, 0 ≤ 1 + u z)
    (hi : Integrable (fun z => u z) (cirPriceGammaLaw ν rate p))
    (hm : ∀ᵐ x : ℝ, m (t,x) = ∫ y, (1 : ℝ) * u (x,y) ∂γ)
    (hk : ∀ᵐ x : ℝ, k (t,x) = ∫ y, (rate*y/ν) * u (x,y) ∂γ)
    (hl : ∀ᵐ x : ℝ, l (t,x) = ∫ y, (rate*y/ν) * e t (x,y) * (1 + u (x,y)) ∂γ)
    (ρ : Measure Z) (hρ : ρ = (cirPriceGammaLaw ν rate p).withDensity
      (fun z => ENNReal.ofReal (1 + u z))) (hprob : IsProbabilityMeasure ρ)
    (hv : Integrable (fun z => cirMarkedPriceVariance ν rate a w e t z) ρ) :
    IsCIRMarkedPhysicalSlice ν rate a p h m w e t ρ := by
  let _ := isProbabilityMeasure_cirPriceOfReference hν hr hp
  let _ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  let d (z : Z) := 1 + u z
  let V (z : Z) := cirMarkedPriceVariance ν rate a w e t z
  let A (z : Z) := a * (1 + h (t,z.1))
  let g (x : ℝ) := a * (1 + h (t,x)) * (1 + m (t,x))
  have hac : (P[p]).prod γ ≪ μ₀ := by
    rw [cirLightEnergyMeasure_withDensity_price hν hr j p hp.1]
    exact withDensity_absolutelyContinuous _ _
  have hd₀ : ∀ᵐ z ∂(P[p]).prod γ, 0 ≤ d z := hac.ae_le hu
  have hd : Measurable d := measurable_const.add (Lp.stronglyMeasurable u).measurable
  have hdI : Integrable d ((P[p]).prod γ) := (integrable_const (1 : ℝ)).add hi
  have hmom := cirLightPhysicalFiber_marked hν hr j u (fun x => m (t,x)) (fun x => k (t,x))
    (fun x => l (t,x)) (e t) hem heb hm hk hl
  have hacp : P[p] ≪ volume := withDensity_absolutelyContinuous _ _
  have h₀ : ∀ᵐ x ∂P[p], (∫ y, d (x,y) ∂γ) = 1 + m (t,x) :=
    (hmom.filter_mono hacp.ae_le).mono fun _ hx => hx.1
  have hc : ∀ᵐ x ∂P[p], (∫ z, V (x,z) * d (x,z) ∂γ) = g x := by
    refine (hmom.filter_mono hacp.ae_le).mono fun x hx => ?_
    have eq (z : ℝ) : V (x,z) * d (x,z) =
        (a * (1+w (t,x))) * (rate*z/ν * (1 + e t (x,z)) * (1 + u (x,z))) := by
      dsimp only [V,d,cirMarkedPriceVariance,cirMarketPriceVariance]
      ring
    simp_rw [eq,integral_const_mul,hx.2]
    have hk₀ : 0 < 1+(k (t,x)+l (t,x)) := (he (t,x)).1
    have hw : 1 + w (t,x) = (1+h (t,x))*(1+m (t,x))/(1+(k (t,x)+l (t,x))) :=
      (he (t,x)).2.2.1
    rw [hw,mul_assoc,div_mul_cancel₀ _ hk₀.ne']
    exact (mul_assoc _ _ _).symm
  have ha : ∀ᵐ x ∂P[p], (∫ y, A (x,y)*d (x,y) ∂γ) = g x := by
    refine h₀.mono fun x hx => ?_
    exact (integral_const_mul (a * (1 + h (t,x))) (fun y => d (x,y))).trans
      (congrArg (a * (1 + h (t,x)) * ·) hx)
  have hA : Integrable A ρ := by
    refine (integrable_const a).mul_bdd (c := 1+B)
      (measurable_const.add (hh.comp measurable_fst)).aestronglyMeasurable ?_
    refine ae_of_all _ fun z => ?_
    exact (norm_add_le (1 : ℝ) (h (t,z.1))).trans (by
      rw [norm_one,Real.norm_eq_abs]
      exact add_le_add le_rfl (hhb z.1))
  subst ρ
  refine ⟨map_fst_withDensity_prod_of_fiber hd₀ hdI h₀,?_⟩
  intro φ B hφ hb
  exact (integrable_and_integral_fst_mul_withDensity_prod_of_fiber hd hd₀ hv hc).2 φ hφ hb |>.trans
    ((integrable_and_integral_fst_mul_withDensity_prod_of_fiber hd hd₀ hA ha).2 φ hφ hb).symm

end DufetelleMath.MathematicalFinance
