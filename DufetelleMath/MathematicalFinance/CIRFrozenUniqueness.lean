/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTriangularComparison
import DufetelleMath.MathematicalFinance.CIRTriangularCIRBounds
import LSV.StrongExistence.CIRFactorIto

/-! Uniqueness in law for the log-price and positive CIR factor with fixed coefficients. -/

open MeasureTheory ProbabilityTheory Set Filter LSV
open scoped NNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {d : OriginalLSVCoefficientValues} {ν rate ξ : ℝ}

/-- Pathwise uniqueness for the scalar CIR coordinate on the positive half-line. -/
private theorem cirFrozenFactorUnique (hT : 0 < d.T) (hr : 0 < rate)
    (c : FactorFirstCoefficients)
    (hb : c.factorDrift = fun z => ξ^2/2*(ν-rate*z.2))
    (hσ : c.factorDiffusion = fun z => ξ*Real.sqrt z.2) :
    d.ScalarFactorPathwiseUniqueForIntegrableDriftIn hT.le c (Ioi 0) := by
  intro Ω _ μ _ ℱ hc B hB hBc X Y J K hXa hYa hJ hK _ _ hX hY hinit hpos
  have he (z : ℝ × ℝ) : c.factorDrift z = (ξ^2/2*rate)*(ν/rate-z.2) := by
    rw [hb,mul_assoc,mul_sub,mul_div_cancel₀ _ hr.ne']
  simp only [he] at hX hY
  rw [hσ] at hJ hK
  exact d.cir_positive_pathwise_unique hT μ ℱ hc B hB hBc X Y J K hXa hYa
    (ξ^2/2*rate) (ν/rate) ξ hJ hK hX hY hinit hpos

/-- Among solutions staying in the positive factor domain, the joint initial
distribution and the prescribed time-price coefficients determine the path law. -/
theorem cirFrozenUniqueness (hT : 0 < d.T) (_hν : 1 < ν) (hrate : 0 < rate) (_hξ : 0 < ξ)
    {m M r : ℝ} {La Lρ : ℝ≥0} (a ρ : ℝ × ℝ → ℝ)
    (ha : Measurable a) (hρ : Measurable ρ)
    (hm : 0 < m) (haB : ∀ t ∈ Icc 0 d.T, ∀ x, a (t,x) ∈ Icc m M)
    (hr : 0 ≤ r) (hr₁ : r < 1) (hρB : ∀ t ∈ Icc 0 d.T, ∀ x, |ρ (t,x)| ≤ r)
    (haL : ∀ t ∈ Icc 0 d.T, LipschitzWith La (fun x => a (t,x)))
    (hρL : ∀ t ∈ Icc 0 d.T, LipschitzWith Lρ (fun x => ρ (t,x)))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → VectorPath d.T} {Y : Ω' → VectorPath d.T}
    (S : d.TriangularCorrelatedSolution hT.le (Ioi 0) a (fun _ => 1)
      (fun z => ξ^2/2*(ν-rate*z.2)) (fun z => ξ*Real.sqrt z.2)
      (fun z => z.2.2) (fun z => ρ (z.1,z.2.1)) P X)
    (S' : d.TriangularCorrelatedSolution hT.le (Ioi 0) a (fun _ => 1)
      (fun z => ξ^2/2*(ν-rate*z.2)) (fun z => ξ*Real.sqrt z.2)
      (fun z => z.2.2) (fun z => ρ (z.1,z.2.1)) Q Y)
    (hinit : IdentDistrib (fun w => X w ⟨0,le_rfl,hT.le⟩) (fun w => Y w ⟨0,le_rfl,hT.le⟩) P Q) :
    IdentDistrib X Y P Q := by
  obtain ⟨hlog,hvar,hcorr⟩ := cirTriangularLocalBounds a ρ hm haB haL hρL
  have hb : Measurable (fun z : ℝ × ℝ => ξ^2/2*(ν-rate*z.2)) := by fun_prop
  have hσ : Measurable (fun z : ℝ × ℝ => ξ*Real.sqrt z.2) := by fun_prop
  have hρ' : Measurable (fun z : ℝ × (ℝ × ℝ) => ρ (z.1,z.2.1)) :=
    hρ.comp (measurable_fst.prodMk measurable_snd.fst)
  exact OriginalLSVCoefficientValues.triangular_correlated_uniqueness_in_law (hT := hT)
    isOpen_Ioi ha measurable_const hb hσ measurable_snd.snd hρ' r hr hr₁
    (fun t ht z => hρB t ht z.1) hlog hvar hcorr
    (cirFrozenFactorUnique (ν := ν) (ξ := ξ) hT hrate _ rfl rfl) S S' hinit

end DufetelleMath.MathematicalFinance
