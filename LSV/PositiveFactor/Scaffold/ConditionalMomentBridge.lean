/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Estimates.ConditionalBudgets
import LSV.PositiveFactor.Scaffold.ExponentBudget

/-! conditional moments for the actual G0 quotient. The primitive
variance moment bounds are separate lemmas to be supplied from P3. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open OriginalLSVCoefficientValues LSV.HestonPreparation

/-- The Hölder pair is chosen using BOTH singularity exponents. -/
theorem positive_conditional_holder (ν γ ω β : ℝ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hω : 0 ≤ ω) (hβ : 1 < β) (hgap : β*(γ+ω) < ν) :
    ∃ a b : ℝ, a.HolderConjugate b ∧ ω*(β*a) < ν ∧ γ*(β*b) < ν := by
  obtain ⟨t,ht,ht1,hL,hU⟩ := holder_midpoint ν γ ω β hν hγ hω (by linarith) hgap
  let a := 1/t
  let b := 1/(1-t)
  have ha : 1 < a := (lt_div_iff₀ ht).2 (by simpa using ht1)
  have hab : a.HolderConjugate b := by
    refine Real.holderConjugate_iff.mpr ⟨ha,?_⟩
    dsimp [a,b]
    field_simp [ht.ne', (sub_pos.mpr ht1).ne'] <;> ring
  refine ⟨a,b,hab,?_,?_⟩
  · simpa only [a,mul_assoc] using hL
  · simpa only [b,mul_assoc] using hU

/-- From primitive M3 integrals to the actual conditional coefficient of
one G0 curve. No assumption of existence of a limiting law. The constant C
can be chosen independently of n using the two strict Hölder margins. -/
theorem positive_curve_conditional_budgets
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {initial : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT 1 (by norm_num) initial)
    (H : OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes Q)
    (β a b : ℝ) (hβ : 1 ≤ β) (hab : a.HolderConjugate b)
    (hip : Integrable (fun w => Real.exp (d.ell w)^(β*a)*Q.density w)
      ((compactTimeMeasure d.T).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))))
    (hin : Integrable (fun w => ((Real.exp (d.ell w))⁻¹)^(β*b)*Q.density w)
      ((compactTimeMeasure d.T).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))))
    (C : ℝ)
    (hR : ∀ᵐ t ∂compactTimeMeasure d.T,
      (∫ z, Real.exp (d.ell (t,z))^(β*a)*Q.density (t,z)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)))^(1/a)*
      (∫ z, ((Real.exp (d.ell (t,z)))⁻¹)^(β*b)*Q.density (t,z)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)))^(1/b) ≤ C) :
    let q := wholeSpaceFactorIntegral Q.density
    ∀ᵐ t ∂compactTimeMeasure d.T,
      let p := fun z : ℝ × ℝ => Q.density (t,z)
      let V := fun z : ℝ × ℝ => Real.exp (d.ell (t,z))
      let M := fun x : ℝ => d.wholeSpaceConditionalMoment Q.density (t,x)
      let K := fun x => M x * Calibration.conditionalMoment (ν := (volume : Measure ℝ))
        p (fun z => (V z)⁻¹) (fun u => q (t,u)) x - 1
      Integrable (fun z => (V z/M z.1)^β*p z) (volume : Measure (ℝ × ℝ)) ∧
      Integrable (fun z => ((V z/M z.1)⁻¹)^β*p z) (volume : Measure (ℝ × ℝ)) ∧
      (∫ z, (V z/M z.1)^β*p z ∂(volume : Measure (ℝ × ℝ))) ≤ C ∧
      (∫ z, ((V z/M z.1)⁻¹)^β*p z ∂(volume : Measure (ℝ × ℝ))) ≤ C ∧
      (∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ K x) ∧
      Integrable (fun x => q (t,x)*(1+K x)^β) volume ∧
      Integrable (fun x => q (t,x)*(K x)^β) volume ∧
      (∫ x, q (t,x)*(1+K x)^β ∂volume) ≤ C ∧
      (∫ x, q (t,x)*(K x)^β ∂volume) ≤ C := by
  intro q
  let τ := compactTimeMeasure d.T
  let v := fun w : ℝ × (ℝ × ℝ) => Real.exp (d.ell w)
  let σ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hp : Integrable Q.density (τ.prod σ) := by
    simp only [σ, ← Measure.volume_eq_prod]
    exact Q.integrable
  have hq : Measurable q := by
    change Measurable (fun tx : ℝ × ℝ => ∫ y,
      Q.density (tx.1,(tx.2,y)) ∂(volume : Measure ℝ))
    exact (Q.measurable.comp (by fun_prop :
      Measurable (fun w : (ℝ × ℝ) × ℝ => (w.1.1,(w.1.2,w.2))))).stronglyMeasurable.integral_prod_right'.measurable
  have hv : Measurable v := Real.continuous_exp.measurable.comp d.ell_measurable
  have hq0 : ∀ᵐ tx ∂τ.prod volume, 0 < q tx := H.core.marginal_positive
  have h := timewise_uniform_conditional_budgets
    (τ := τ) (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    Q.density v q β a b hβ hab hp (ae_of_all _ Q.nonnegative) Q.measurable hv hq
    (fun _ => Real.exp_pos _) hq0 (ae_of_all _ (fun _ => rfl)) hip hin C hR
  have hM := Measure.ae_ae_of_ae_prod H.core.conditional_identification
  filter_upwards [h,hM] with t ht hm
  dsimp only at ht ⊢
  let p := fun z : ℝ × ℝ => Q.density (t,z)
  let V := fun z : ℝ × ℝ => Real.exp (d.ell (t,z))
  let m := Calibration.conditionalMoment (ν := (volume : Measure ℝ)) p V (fun x => q (t,x))
  let M := fun x => d.wholeSpaceConditionalMoment Q.density (t,x)
  have hm' : M =ᵐ[volume] m := hm
  let k := fun x => m x * Calibration.conditionalMoment (ν := (volume : Measure ℝ)) p
    (fun z => (V z)⁻¹) (fun u => q (t,u)) x - 1
  let K := fun x => M x * Calibration.conditionalMoment (ν := (volume : Measure ℝ)) p
    (fun z => (V z)⁻¹) (fun u => q (t,u)) x - 1
  have hK : k =ᵐ[volume] K := hm'.symm.mono (fun x hx => by dsimp [k,K]; rw [hx])
  have hmProd : (fun z : ℝ × ℝ => m z.1) =ᵐ[σ] (fun z => M z.1) :=
    Measure.quasiMeasurePreserving_fst.ae hm'.symm
  have hw : (fun z => (V z/m z.1)^β*p z) =ᵐ[σ]
      (fun z => (V z/M z.1)^β*p z) :=
    hmProd.mono (fun z hz => by dsimp only at hz ⊢; rw [hz])
  have hwi : (fun z => ((V z/m z.1)⁻¹)^β*p z) =ᵐ[σ]
      (fun z => ((V z/M z.1)⁻¹)^β*p z) :=
    hmProd.mono (fun z hz => by dsimp only at hz ⊢; rw [hz])
  have hk₁ : (fun x => q (t,x)*(1+k x)^β) =ᵐ[volume]
      (fun x => q (t,x)*(1+K x)^β) := hK.mono (fun x hx => by dsimp only; rw [hx])
  have hk₀ : (fun x => q (t,x)*(k x)^β) =ᵐ[volume]
      (fun x => q (t,x)*(K x)^β) := hK.mono (fun x hx => by dsimp only; rw [hx])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.volume_eq_prod]
    exact ht.1.congr hw
  · rw [Measure.volume_eq_prod]
    exact ht.2.1.congr hwi
  · rw [Measure.volume_eq_prod, ← integral_congr_ae hw]
    exact ht.2.2.1
  · rw [Measure.volume_eq_prod, ← integral_congr_ae hwi]
    exact ht.2.2.2.1
  · filter_upwards [ht.2.2.2.2.1,hK] with x hx he
    change 0 ≤ K x
    rw [← he]
    exact hx
  · exact ht.2.2.2.2.2.1.congr hk₁
  · exact ht.2.2.2.2.2.2.1.congr hk₀
  · rw [← integral_congr_ae hk₁]
    exact ht.2.2.2.2.2.2.2.1
  · rw [← integral_congr_ae hk₀]
    exact ht.2.2.2.2.2.2.2.2


end
end LSV.PositiveFactor.Scaffold
