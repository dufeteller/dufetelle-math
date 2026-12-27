/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalFactorStrictPositivity
import DufetelleMath.MathematicalFinance.CIRInitialLyapunovMoments
import DufetelleMath.MathematicalFinance.CIRMovingGammaTests
import DufetelleMath.MathematicalFinance.PerturbedCIRUpperBoundary

/-! Strict positivity for small perturbed CIR coefficients with a gamma entrance. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open LSV

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} [Fact (0 ≤ d.T)]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}

local notation "Θ" => Icc (0 : ℝ) d.T
local notation "t₀" => (⟨0,le_rfl,hT.le⟩ : Θ)

/-- The strictly Feller neighborhood is positive along every existing continuous
local Brownian factor with the original gamma entrance. -/
theorem exists_perturbedCIRGammaEntrance_radius_of_strictFeller
    {κ θ ξ ν rate : ℝ} (hκ : 0 < κ) (hF : ξ^2 < 2*κ*θ) (hν : 0 < ν) (hr : 0 < rate) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧
      ∀ (eb es : ℝ × ℝ → ℝ), Measurable eb → Measurable es →
        (∀ z, |eb z| ≤ η) → (∀ z, |es z| ≤ η) →
        let b (z : ℝ × ℝ) := κ*(θ-z.2)+(1+z.2)*eb z
        let σ (z : ℝ × ℝ) := ξ*Real.sqrt z.2*(1+es z)
        ∀ (W : Θ → Ω → ℝ) (X J : Ω → C(Θ,ℝ)),
          relativeCompletedFiltration μ ℱ = ℱ →
          FiniteHorizonBrownian d.T hT.le μ ℱ W → (∀ ω, Continuous (W · ω)) →
          StronglyAdapted ℱ (fun t ω => X ω t) →
          IsStronglyProgressive ℱ (fun t ω => σ (t.val,X ω t)) →
          (∀ᵐ ω ∂μ, ∀ t, X ω t = X ω t₀+J ω t+
            ∫ s in Ioc 0 t.val, b (s,X ω (scalarTimeClamp d.T hT.le s))) →
          d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
            (d.progressiveRealExtension hT.le (fun t ω => σ (t.val,X ω t))) J →
          Measure.map (fun ω => X ω t₀) μ = gammaMeasure ν rate →
          ∀ᵐ ω ∂μ, ∀ t : Θ, 0 < X ω t := by
  obtain ⟨η,hη,hη₁,hA,hB,hMargin,hCoef⟩ := exists_perturbedCIR_feller_budget hκ hF
  let A := κ*θ-η
  let B := κ+η
  let v := ξ^2*(1+η)^2
  have hv : 0 ≤ v := by positivity
  have hvA : v < 2*A := by
    change v+(2*κ*θ-ξ^2)/2 ≤ 2*A at hMargin
    linarith only [hMargin,hF]
  obtain ⟨p,hp,_,hpF,hGamma⟩ := exists_cirBoundary_inversePower_with_gammaMoment hν hr hv hvA
  refine ⟨η,hη,hη₁,?_⟩
  intro eb es heb hes hEb hEs b σ W X J hc hW hWc hXa hσp hX hJ hLaw
  let L (n : ℕ) : ℝ := (n : ℝ)+1
  let ε (n : ℕ) : ℝ := (L n)⁻¹
  have hL₁ (n : ℕ) : 1 ≤ L n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun z => ((tendsto_atTop.1 tendsto_natCast_atTop_atTop) z).mono ?_
    intro n hn
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  have hε (n : ℕ) : 0 < ε n := inv_pos.mpr (zero_lt_one.trans_le (hL₁ n))
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have ha (n : ℕ) : (1 : ℝ) ∈ Icc (ε n) (L n) := ⟨inv_le_one_of_one_le₀ (hL₁ n),hL₁ n⟩
  let D (n : ℕ) := Real.sqrt (v*L n)
  let E (n : ℕ) := B*L n+κ*θ+η*(1+L n)
  have hPos : 0 ≤ κ*θ := by nlinarith only [hF,sq_nonneg ξ]
  have hE (n : ℕ) : 0 ≤ E n :=
    add_nonneg (add_nonneg (mul_nonneg hB.le (zero_le_one.trans (hL₁ n))) hPos)
      (mul_nonneg hη.le (add_nonneg zero_le_one (zero_le_one.trans (hL₁ n))))
  have hLoc (n : ℕ) (t : ℝ) (_ : t ∈ Ioc 0 d.T) (y : ℝ) (hy : y ∈ Icc (ε n) (L n)) :
      |σ (t,y)| ≤ D n ∧ |b (t,y)| ≤ E n := by
    have hy₀ : 0 ≤ y := (hε n).le.trans hy.1
    have hbnd := hCoef y (eb (t,y)) (es (t,y)) 0 hy₀ (hEb _) (hEs _) (by simpa using hη.le)
    have hsq : σ (t,y)^2 ≤ v*L n := hbnd.2.1.trans (mul_le_mul_of_nonneg_left hy.2 hv)
    have hV : 0 ≤ v*L n := mul_nonneg hv (zero_le_one.trans (hL₁ n))
    have hsq' : (σ (t,y))^2 ≤ (D n)^2 := hsq.trans_eq (Real.sq_sqrt hV).symm
    refine ⟨(sq_le_sq.mp hsq').trans_eq (abs_of_nonneg (Real.sqrt_nonneg _)),abs_le.mpr ⟨?_,?_⟩⟩
    · have h := mul_le_mul_of_nonneg_left hy.2 hB.le
      have hLower : A-B*y ≤ b (t,y) := hbnd.1
      dsimp only [E]
      nlinarith only [hLower,h,hA,hPos,mul_nonneg hη.le (add_nonneg zero_le_one (zero_le_one.trans (hL₁ n)))]
    · have hu : b (t,y) ≤ κ*θ+η*(1+y) := perturbedCIR_drift_upper hκ.le hy₀ (hEb _)
      have hd := mul_le_mul_of_nonneg_left (add_le_add_left hy.2 1) hη.le
      dsimp only [E]
      nlinarith only [hu,hd,mul_nonneg hB.le (zero_le_one.trans (hL₁ n))]
  have hMeas0 : Measurable (fun ω => X ω t₀) := ((hXa t₀).mono (ℱ.le t₀)).measurable
  have hMoment : Integrable (fun ω => (X ω t₀)^(-p)) μ :=
    (hLaw.symm ▸ hGamma).comp_measurable hMeas0
  have hGammaPos : ∀ᵐ y ∂gammaMeasure ν rate, 0 < y := by
    let : NullSingletonClass (gammaMeasure ν rate) := by unfold gammaMeasure; infer_instance
    filter_upwards [ae_nonneg_gammaMeasure ν rate,(gammaMeasure ν rate).ae_ne (0 : ℝ)] with y hy hne
    exact lt_of_le_of_ne hy hne.symm
  have hInit : ∀ᵐ ω ∂μ, 0 < X ω t₀ := ae_of_ae_map hMeas0.aemeasurable (hLaw.symm ▸ hGammaPos)
  have hb : Measurable b := (measurable_const.mul (measurable_const.sub measurable_snd)).add
    ((measurable_const.add measurable_snd).mul heb)
  have hσ : Measurable σ := (measurable_const.mul (Real.continuous_sqrt.measurable.comp measurable_snd)).mul
    (measurable_const.add hes)
  exact cirLocalFactor_ae_strictlyPositive (hT := hT) hc W hW hWc X J hXa σ b hσ hb hσp hX hJ
    hB.le hp hpF.le (fun t _ y hy =>
      let h := hCoef y (eb (t,y)) (es (t,y)) 0 hy.le (hEb _) (hEs _) (by simpa using hη.le)
      ⟨h.1,h.2.1⟩) ε L hε hε₀ hL ha D E (fun _ => Real.sqrt_nonneg _) hE hLoc hInit hMoment

end DufetelleMath.MathematicalFinance
