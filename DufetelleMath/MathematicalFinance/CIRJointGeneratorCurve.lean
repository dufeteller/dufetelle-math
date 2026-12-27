/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalGeneratorTest
import DufetelleMath.MathematicalFinance.CIRJointTestMultiplier
import DufetelleMath.MathematicalFinance.CIRMassTestCurve

/-! Continuous price-weighted generator tests in the closed CIR energy graph. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ}

private theorem generatorTest_memLp_derivativeJet (ν rate : ℝ) (m : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure m] {φ : ℝ × ℝ → ℝ} (hφ : IsCIRGeneratorTest φ) :
    MemLp (cirEnergyDerivativeJet ν rate φ) ⊤ m := by
  have hc : Continuous (cirEnergyDerivativeJet ν rate φ) := by
    unfold cirEnergyDerivativeJet
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact (Real.continuous_sqrt.comp
        (show Continuous (fun z : ℝ × ℝ => rate*z.2/ν) by fun_prop)).mul hφ.price.1.continuous
    · exact (Real.continuous_sqrt.comp continuous_snd).mul hφ.factor.1.continuous
  apply hc.memLp_of_hasCompactSupport
  apply (hφ.2.fderiv (𝕜 := ℝ)).mono'
  intro z hz
  by_contra hn
  have he : fderiv ℝ φ z = 0 := image_eq_zero_of_notMem_tsupport hn
  exact hz (by ext i; fin_cases i <;> simp [cirEnergyDerivativeJet,he])

private theorem generatorTest_multiplier_component_ae (m : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure m] (φ : ℝ × ℝ → ℝ) (hφ : IsCIRGeneratorTest φ)
    (h₀ : MemLp φ ⊤ m) (h₁ : MemLp (cirEnergyDerivativeJet ν rate φ) ⊤ m)
    (u : cirClosedEnergyGraph ν rate m) (i : Fin 3) :
    let S := cirClosedEnergyGraph_component ν rate m
    S i (cirClosedEnergyGraph_jointMultiplier m φ hφ.1 h₀ h₁ u) =ᵐ[m] fun z =>
      φ z * S i u z + S 0 u z * cirEnergyDerivativeJet ν rate φ z i := by
  intro S
  let v := cirClosedEnergyGraph_jointMultiplier m φ hφ.1 h₀ h₁ u
  let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  have hP (w : cirClosedEnergyGraph ν rate m) : S i w =ᵐ[m] fun z => P (w.val z) :=
    P.coeFn_compLpL w.val
  filter_upwards [hP v, hP u, cirClosedEnergyGraph_jointMultiplier_ae m φ hφ.1 h₀ h₁ u]
    with z hv hu hz
  change v.val z = _ at hz
  change S i v z = _
  rw [hv, hu, hz, map_add, map_smul, map_smul]
  rfl

variable (hν : 1 < ν) (hr : 0 < rate)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "Θ" => Icc (0 : ℝ) T

include hν hr in
/-- The mass test and its product with a fixed generator test give continuous
curves in the same energy graph, with the physical weighted partial derivatives. -/
theorem exists_cirJointGeneratorTestCurve (hT : 0 ≤ T) (f : ℝ → ℝ → ℝ)
    (hsmooth : ∀ t ∈ Θ, ContDiff ℝ ∞ (f t)) {B : ℝ}
    (hB : ∀ t ∈ Θ, ∀ x, ‖f t x‖ ≤ B ∧ ‖deriv (f t) x‖ ≤ B)
    (hf : ∀ x, ContinuousOn (fun t => f t x) Θ)
    (hd : ∀ x, ContinuousOn (fun t => deriv (f t) x) Θ)
    (φ : ℝ × ℝ → ℝ) (hφ : IsCIRGeneratorTest φ) :
    ∃ w v : ℝ → V, ContinuousOn w Θ ∧ ContinuousOn v Θ ∧ ∀ t ∈ Θ,
      (∀ᵐ z ∂μ, S[0] (w t) z = f t z.1) ∧
      (∀ᵐ z ∂μ, S[0] (v t) z = f t z.1 * φ z ∧
        S[1] (v t) z = Real.sqrt (rate*z.2/ν) *
          (deriv (f t) z.1 * φ z + f t z.1 * cirPricePartial φ z) ∧
        S[2] (v t) z = Real.sqrt z.2 * (f t z.1 * cirFactorPartial φ z)) := by
  obtain ⟨w, hw, hobs⟩ := exists_cirMassTestCurve hν hr hT f hsmooth hB hf hd
  have h₀ : MemLp φ ⊤ μ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have h₁ := generatorTest_memLp_derivativeJet ν rate μ hφ
  let M := cirClosedEnergyGraph_jointMultiplier μ φ hφ.1 h₀ h₁
  refine ⟨w, M ∘ w, hw, M.continuous.comp_continuousOn hw, ?_⟩
  intro t ht
  obtain ⟨hw₀, hw₁, hw₂⟩ := hobs t ht
  refine ⟨hw₀, ?_⟩
  have hcomp := generatorTest_multiplier_component_ae μ φ hφ h₀ h₁ (w t)
  filter_upwards [hcomp 0, hcomp 1, hcomp 2, hw₀, hw₁, Lp.coeFn_zero ℝ 2 μ]
    with z hv₀ hv₁ hv₂ hx hd' hz
  change (0 : Lp ℝ 2 μ) z = 0 at hz
  simp only [Function.comp_apply, M, hv₀, hv₁, hv₂, hx, hd', hw₂, hz]
  change φ z * f t z.1 + f t z.1 * 0 = _ ∧
    φ z * (deriv (f t) z.1 * Real.sqrt (rate*z.2/ν)) +
      f t z.1 * (Real.sqrt (rate*z.2/ν) * cirPricePartial φ z) = _ ∧
    φ z * 0 + f t z.1 * (Real.sqrt z.2 * cirFactorPartial φ z) = _
  constructor
  · ring
  constructor <;> ring

end DufetelleMath.MathematicalFinance
