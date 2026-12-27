/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightPriceCoefficientLift
import DufetelleMath.MathematicalFinance.CIRPriceShiftCoefficients

/-! Lift the same bounded price field to both stationary energy weights. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "B[" b "]" => (Lp ℝ ⊤ μ[b] : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)

include hν hr
private theorem quasiMeasurePreserving_cirPriceCoefficient_fst :
    Measure.QuasiMeasurePreserving Prod.fst μ[heavy] w := by
  let γ := gammaMeasure ν rate
  let σ := γ.withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  let _ : IsFiniteMeasure σ := cirFactorEnergyMeasure_finite hν hr heavy
  exact Measure.quasiMeasurePreserving_fst (ν := σ)

private theorem memLp_cirPriceCoefficientWeight (b : B₀) :
    MemLp (fun z => b z.1) ⊤ μ[heavy] := by
  let q := quasiMeasurePreserving_cirPriceCoefficient_fst hν hr j heavy
  exact memLp_top_of_bound ((Lp.aestronglyMeasurable b).comp_quasiMeasurePreserving q) ‖b‖
    (q.ae (ae_norm_le_Lp_top b))

private noncomputable def cirPriceCoefficientWeightValue (b : B₀) : B[heavy] :=
  (memLp_cirPriceCoefficientWeight hν hr j heavy b).toLp (fun z => b z.1)

private theorem cirPriceCoefficientWeightValue_ae (b : B₀) :
    cirPriceCoefficientWeightValue hν hr j heavy b =ᵐ[μ[heavy]] fun z => b z.1 :=
  (memLp_cirPriceCoefficientWeight hν hr j heavy b).coeFn_toLp

/-- The factor-constant lift of a price field is contractive in the
essential supremum norm at either energy weight. -/
noncomputable def cirPriceCoefficientLiftWeight : B₀ →L[ℝ] B[heavy] := by
  let L : B₀ →ₗ[ℝ] B[heavy] :=
    { toFun := cirPriceCoefficientWeightValue hν hr j heavy
      map_add' a b := by
        apply Lp.ext
        let q := quasiMeasurePreserving_cirPriceCoefficient_fst hν hr j heavy
        let F := cirPriceCoefficientWeightValue hν hr j heavy
        filter_upwards [cirPriceCoefficientWeightValue_ae hν hr j heavy (a+b),
          cirPriceCoefficientWeightValue_ae hν hr j heavy a,cirPriceCoefficientWeightValue_ae hν hr j heavy b,
          q.ae (Lp.coeFn_add a b),Lp.coeFn_add (F a) (F b)] with z h h₀ h₁ h₂ h₃
        change F (a+b) z = (F a+F b : B[heavy]) z
        rw [show F (a+b) z = (a+b : B₀) z.1 from h,
          show (F a+F b : B[heavy]) z = F a z+F b z from h₃,
          show F a z = a z.1 from h₀,show F b z = b z.1 from h₁]
        exact h₂
      map_smul' r a := by
        apply Lp.ext
        let q := quasiMeasurePreserving_cirPriceCoefficient_fst hν hr j heavy
        let F := cirPriceCoefficientWeightValue hν hr j heavy
        filter_upwards [cirPriceCoefficientWeightValue_ae hν hr j heavy (r • a),
          cirPriceCoefficientWeightValue_ae hν hr j heavy a,q.ae (Lp.coeFn_smul r a),Lp.coeFn_smul r (F a)]
          with z h h₀ h₁ h₂
        change F (r • a) z = (r • F a : B[heavy]) z
        rw [show F (r • a) z = (r • a : B₀) z.1 from h,
          show (r • F a : B[heavy]) z = r • F a z from h₂,show F a z = a z.1 from h₀]
        exact h₁ }
  exact L.mkContinuous 1 fun b => by
    change ‖cirPriceCoefficientWeightValue hν hr j heavy b‖ ≤ 1*‖b‖
    rw [one_mul]
    apply cirCoefficient_norm_le_of_ae j heavy (norm_nonneg _)
    filter_upwards [cirPriceCoefficientWeightValue_ae hν hr j heavy b,
      (quasiMeasurePreserving_cirPriceCoefficient_fst hν hr j heavy).ae (ae_norm_le_Lp_top b)] with z hz h
    simpa only [hz] using h

/-- The lifted coefficient is the same price-only function in both spaces. -/
theorem cirPriceCoefficientLiftWeight_ae (b : B₀) :
    cirPriceCoefficientLiftWeight hν hr j heavy b =ᵐ[μ[heavy]] fun z => b z.1 :=
  cirPriceCoefficientWeightValue_ae hν hr j heavy b

/-- At the light weight the common construction recovers the historical lift. -/
theorem cirPriceCoefficientLiftWeight_light (b : B₀) :
    cirPriceCoefficientLiftWeight hν hr j false b = cirLightPriceCoefficientLift hν hr j b :=
  Lp.ext ((cirPriceCoefficientLiftWeight_ae hν hr j false b).trans (cirLightPriceCoefficientLift_ae hν hr j b).symm)

/-- Continuous price paths give the same physical representative at
almost every date under either of the stationary weights. -/
noncomputable def cirBochnerPriceCoefficientWeight (hT : 0 ≤ T) (b : C(Θ,B₀)) : Lp B[heavy] ⊤ τ :=
  boundedBochnerTimePath hT ⟨fun t => cirPriceCoefficientLiftWeight hν hr j heavy (b t),
    (cirPriceCoefficientLiftWeight hν hr j heavy).continuous.comp b.continuous⟩

/-- The two Bochner fields agree on the light measure at almost every time. -/
theorem cirBochnerPriceCoefficientWeight_agrees (hT : 0 ≤ T) (b : C(Θ,B₀)) :
    ∀ᵐ t ∂τ, cirBochnerPriceCoefficientWeight hν hr j true hT b t =ᵐ[μ[false]]
      cirLightBochnerPriceCoefficient hν hr j hT b t := by
  let c : C(Θ,B[true]) := ⟨fun t => cirPriceCoefficientLiftWeight hν hr j true (b t),
    (cirPriceCoefficientLiftWeight hν hr j true).continuous.comp b.continuous⟩
  have hAC : μ[false] ≪ μ[true] := Measure.absolutelyContinuous_of_le (by
    rw [cirLightEnergyMeasure_eq_prod]; exact cirLightMeasure_le hν hr j true)
  filter_upwards [boundedBochnerTimePath_ae hT c,cirLightBochnerPriceCoefficient_ae hν hr j hT b]
    with t ht ht₀
  have ht' : cirBochnerPriceCoefficientWeight hν hr j true hT b t = c (projIcc 0 T hT t) := ht
  exact (EventuallyEq.of_eq (congrArg (fun z : B[true] => (z : (ℝ × ℝ) → ℝ)) ht')).trans
    ((hAC.ae_eq (cirPriceCoefficientLiftWeight_ae hν hr j true (b (projIcc 0 T hT t)))).trans ht₀.symm)

end DufetelleMath.MathematicalFinance
