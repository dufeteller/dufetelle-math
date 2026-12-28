/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantPriceGraph

/-! The original gamma marginal lifted as a factor-constant closed jet. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

private theorem memLp_cirGammaInverseRoot {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) :
    MemLp (fun y => (Real.sqrt (rate*y/ν))⁻¹) 2 (gammaMeasure ν rate) := by
  have h := (cirRankOneFactorProfiles_memLp hν hr false).2
  simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal_one] at h
  have e : (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 := rfl
  rwa [e,withDensity_one] at h

/-- The horizontal derivative of the original gamma marginal is a
bounded factor moment of the physical gradient coordinate. -/
noncomputable def cirClosedEnergyMarginalDerivative {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) :=
  cirClosedEnergyFactorMoment hν hr j heavy (memLp_cirGammaInverseRoot hν hr) 1

private theorem cirMarginalValues_on_test {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] (v : cirInteriorTests) :
    let γ := gammaMeasure ν rate
    let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
    let μ := cirEnergyMeasure ν rate j heavy
    let J := cirInteriorTestOnGraph ν rate μ v
    let l (x : ℝ) := ∫ y, v.val (x,y) ∂γ
    (cirClosedEnergyMarginal hν hr j heavy J =ᵐ[w] l) ∧
    (cirClosedEnergyMarginalDerivative hν hr j heavy J =ᵐ[w] deriv l) := by
  intro γ w μ J l
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hΓ : ∀ᵐ y ∂γ, 0 < y := by
    let : NullSingletonClass γ := by dsimp [γ,gammaMeasure]; infer_instance
    filter_upwards [ae_nonneg_gammaMeasure ν rate,γ.ae_ne (0 : ℝ)] with y hy hy₀
    exact lt_of_le_of_ne hy hy₀.symm
  have hAC := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j heavy)
  have hv (i : Fin 3) := Measure.ae_ae_of_ae_prod
    (hAC.ae_eq (cirClosedEnergyGraph_component_on_test ν rate μ i v))
  have hSmooth := DufetelleMath.Analysis.smooth_compactSupport_marginal_projection γ v.prop.1 v.prop.2.1
  constructor
  · refine (cirClosedEnergyMarginal_ae hν hr j heavy J).trans ?_
    filter_upwards [hv 0] with x hx
    exact integral_congr_ae hx
  · refine (cirClosedEnergyFactorMoment_ae hν hr j heavy (memLp_cirGammaInverseRoot hν hr) 1 J).trans ?_
    filter_upwards [hv 1] with x hx
    change (∫ y, (Real.sqrt (rate*y/ν))⁻¹*cirClosedEnergyGraph_component ν rate μ 1 J (x,y) ∂γ) = deriv l x
    rw [hSmooth.2.2 x]
    apply integral_congr_ae
    filter_upwards [hx,hΓ] with y hxy hy
    change cirClosedEnergyGraph_component ν rate μ 1 J (x,y) =
      Real.sqrt (rate*y/ν)*fderiv ℝ v.val (x,y) (1,0) at hxy
    rw [hxy, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (div_pos (mul_pos hr hy) (by linarith))).ne', one_mul]

private noncomputable def cirConstantMeanField {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3)) 2 (cirEnergyMeasure ν rate j heavy) := by
  let μ := cirEnergyMeasure ν rate j heavy
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let τ := (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  let E := EuclideanSpace ℝ (Fin 3)
  let e (i : Fin 3) : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 i (1 : ℝ))
  have : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  have : IsFiniteMeasure τ := cirFactorEnergyMeasure_finite hν hr heavy
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 τ := memLp_const 1
  let P := productL2TensorRight w h1
  let T := cirRankOneFactorLift hν hr j heavy false
  let M := cirClosedEnergyMarginal hν hr j heavy
  let X := cirClosedEnergyMarginalDerivative hν hr j heavy
  exact ((e 0).compLpL 2 μ).comp (P.comp M)+((e 1).compLpL 2 μ).comp (T.comp X)

private theorem cirConstantMeanField_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    cirConstantMeanField hν hr j heavy u =ᵐ[cirEnergyMeasure ν rate j heavy]
      cirConstantPriceJet ν rate (cirClosedEnergyMarginal hν hr j heavy u)
        (cirClosedEnergyMarginalDerivative hν hr j heavy u) := by
  let μ := cirEnergyMeasure ν rate j heavy
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let τ := (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  let E := EuclideanSpace ℝ (Fin 3)
  let e (i : Fin 3) : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 i (1 : ℝ))
  have : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  have : IsFiniteMeasure τ := cirFactorEnergyMeasure_finite hν hr heavy
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 τ := memLp_const 1
  let m := cirClosedEnergyMarginal hν hr j heavy u
  let d := cirClosedEnergyMarginalDerivative hν hr j heavy u
  let p := productL2TensorRight w h1 m
  let q := cirRankOneFactorLift hν hr j heavy false d
  let P := (e 0).compLpL 2 μ p
  let Q := (e 1).compLpL 2 μ q
  change (P+Q : Lp E 2 μ) =ᵐ[μ] cirConstantPriceJet ν rate m d
  filter_upwards [Lp.coeFn_add P Q,(e 0).coeFn_compLpL p,(e 1).coeFn_compLpL q,
    productL2TensorRight_ae w h1 m,cirRankOneFactorLift_ae hν hr j heavy false d] with z hs hP hQ hp hq
  change P z = e 0 (p z) at hP
  change Q z = e 1 (q z) at hQ
  change p z = m z.1*1 at hp
  change q z = d z.1*Real.sqrt (rate*z.2/ν) at hq
  rw [hs,Pi.add_apply,hP,hQ,hp,hq,mul_one]
  ext i
  have he (b c : ℝ) (i : Fin 3) : (e 0 b+e 1 c).ofLp i =
      b * (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) i+c * (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) i := rfl
  rw [he]
  fin_cases i <;> simp [cirConstantPriceJet,mul_comm]

/-- The original gamma marginal has a bounded factor-constant lift into
the closed energy graph. -/
noncomputable def cirClosedConstantMeanLift {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) := by
  let μ := cirEnergyMeasure ν rate j heavy
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let τ := (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  let γ := gammaMeasure ν rate
  let E := EuclideanSpace ℝ (Fin 3)
  let P := cirConstantMeanField hν hr j heavy
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have : IsFiniteMeasure τ := cirFactorEnergyMeasure_finite hν hr heavy
  have : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  refine P.codRestrict _ fun u => ?_
  have hClosed : IsClosed (cirClosedEnergyGraph ν rate μ : Set (Lp E 2 μ)) :=
    (cirInteriorTestJetLinearMap ν rate μ).range.isClosed_topologicalClosure
  refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u (hClosed.preimage P.continuous) ?_
  intro v
  let x := cirInteriorTestOnGraph ν rate μ v
  let l (z : ℝ) := ∫ y, v.val (z,y) ∂γ
  have hSmooth := DufetelleMath.Analysis.smooth_compactSupport_marginal_projection γ v.prop.1 v.prop.2.1
  have hL : MemLp l 2 w := hSmooth.1.continuous.memLp_of_hasCompactSupport hSmooth.2.1
  have hD : MemLp (deriv l) 2 w :=
    ((hSmooth.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_deriv_one).memLp_of_hasCompactSupport
      hSmooth.2.1.deriv
  have h := memLp_cirConstantPriceJet hν hr j heavy hL hD
  have e : P x = h.toLp (cirConstantPriceJet ν rate l (deriv l)) := by
    apply Lp.ext
    obtain ⟨h₀,h₁⟩ := cirMarginalValues_on_test hν hr j heavy v
    let hP := Measure.quasiMeasurePreserving_fst (μ := w) (ν := τ)
    filter_upwards [cirConstantMeanField_ae hν hr j heavy x,hP.ae_eq_comp h₀,hP.ae_eq_comp h₁,
      h.coeFn_toLp] with z hz hL' hD' hJ
    change P x z = cirConstantPriceJet ν rate (cirClosedEnergyMarginal hν hr j heavy x)
      (cirClosedEnergyMarginalDerivative hν hr j heavy x) z at hz
    change cirClosedEnergyMarginal hν hr j heavy x z.1 = l z.1 at hL'
    change cirClosedEnergyMarginalDerivative hν hr j heavy x z.1 = deriv l z.1 at hD'
    rw [hz,hJ]
    simp only [cirConstantPriceJet,hL',hD']
  change P x ∈ cirClosedEnergyGraph ν rate μ
  rw [e]
  exact cirConstantPriceJet_mem_closedEnergyGraph hν hr j heavy l hSmooth.1 hSmooth.2.1 h

/-- The constant lift has exactly the original gamma mean as state,
and its factor derivative vanishes. -/
theorem cirClosedConstantMeanLift_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    (cirClosedConstantMeanLift hν hr j heavy u).val =ᵐ[μ]
      cirConstantPriceJet ν rate (cirClosedEnergyMarginal hν hr j heavy u)
        (cirClosedEnergyMarginalDerivative hν hr j heavy u) :=
  cirConstantMeanField_ae hν hr j heavy u

end DufetelleMath.MathematicalFinance
