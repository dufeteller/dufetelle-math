/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedFiniteBracketDriverCompatibility
import LSV.LocalizedVariableBracketFiniteCompensator
import LSV.LocalizedVariableBracketFiniteEnergy
import LSV.L1MartingaleLimit
import LSV.ScalarMomentErrorBounds

/-! Martingale identities of genuine bracket-energy integrals in their own filtration. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

private theorem abs_error_tendsto_of_square_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ n, MemLp (X n) 2 μ) (hY : MemLp Y 2 μ)
    (h : Tendsto (fun n => ∫ ω, (X n ω - Y ω)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ‖X n ω - Y ω‖ ∂μ) atTop (𝓝 0) := by
  have hbound n := integral_abs_mul_le_sqrt μ (fun ω => X n ω - Y ω) (fun _ => 1)
    ((hX n).sub hY) (memLp_const 1)
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun n => ?_) (by simpa only [Real.sqrt_zero] using h.sqrt)
  simpa only [Real.norm_eq_abs, abs_one, mul_one, one_pow, integral_const, probReal_univ,
    one_smul, Real.sqrt_one] using hbound n

/-- The elementary approximants are martingales for the given driver in the
current filtration. Mean-square convergence yields the same property for the
adapted representative of the bounded integral. -/
theorem IsUniformGridBracketDensityItoIntegral.isMartingale
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W J : Icc (0 : ℝ) d.T → Ω → ℝ} {θ F : ℝ → Ω → ℝ}
    (hJ : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ F J)
    (hW : Martingale W ℱ μ) (hW2 : ∀ t, MemLp (W t) 2 μ) (hJa : StronglyAdapted ℱ J) :
    Martingale J ℱ μ := by
  obtain ⟨H, C, -, hHa, hHb, -, hL⟩ := hJ.approximation
  let S n := elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (H n) (n + 1)
  have hSM (n) : Martingale (S n) ℱ μ :=
    elementaryMartingaleProcess_martingale μ ℱ W hW hW2 _
      (d.scalarNormalizationGrid_monotone hT n) _ (hHa n) (C n) (hHb n) (n + 1)
  have hS2 (n t) : MemLp (S n t) 2 μ := elementaryMartingaleProcess_memLp_two μ W hW2
    _ _ (n + 1) (fun k _ => ((hHa n k).mono (ℱ.le _)).aestronglyMeasurable)
      (C n) (fun k _ => hHb n k) t
  exact martingale_of_L1_limit μ ℱ S hSM J hJa (fun t => (hJ.integral_memLp t).integrable (by norm_num))
    (fun t => abs_error_tendsto_of_square_error μ (fun n => S n t) (J t)
      (fun n => hS2 n t) (hJ.integral_memLp t) (hL t))

/-- Finite bracket-energy completion preserves martingales as well, so the
martingale field can be proved after pulling an adapted integral to a new
filtration with the prescribed martingale driver. -/
theorem IsFiniteBracketEnergyItoIntegral.isMartingale
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W J : Icc (0 : ℝ) d.T → Ω → ℝ} {θ F : ℝ → Ω → ℝ}
    (hJ : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ F J)
    (hW : Martingale W ℱ μ) (hW2 : ∀ t, MemLp (W t) 2 μ) (hJa : StronglyAdapted ℱ J) :
    Martingale J ℱ μ := by
  obtain ⟨Fn, Jn, hJn, hJna, -, hL⟩ := hJ.approximation
  refine martingale_of_L1_limit μ ℱ Jn (fun n => (hJn n).isMartingale (hT := hT) hW hW2 (hJna n)) J
    hJa (fun t => (hJ.integral_memLp t).integrable (by norm_num)) ?_
  intro t
  exact abs_error_tendsto_of_square_error μ (fun n => Jn n t) (J t)
    (fun n => (hJn n).integral_memLp t) (hJ.integral_memLp t) (hL t)

/-- The compensator of a transported finite-energy integral is recovered
from the bracket of the actual target driver, in a relatively complete
filtration. Comparing the two true integrals uses the finite-energy locality
lemma with the terminal stop. -/
theorem IsFiniteBracketEnergyItoIntegral.martingaleCompensator
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    {W U J : Icc (0 : ℝ) d.T → Ω → ℝ} {θ : ℝ → Ω → ℝ}
    (hJ : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ (d.progressiveRealExtension hT.le U) J)
    (hW : Martingale W ℱ μ) (hW2 : ∀ t, MemLp (W t) 2 μ)
    (hWc : ∀ ω, Continuous (W · ω)) (hJa : StronglyAdapted ℱ J)
    (hJc : ∀ ω, Continuous (J · ω)) (hU : IsStronglyProgressive ℱ U)
    (hθm : Measurable (fun w : ℝ × Ω => θ w.1 w.2))
    (hθi : Integrable (fun w : Ω × ℝ => θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐ w ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ θ w.2 w.1)
    (hQ : Martingale (fun t ω => (W t ω)^2 - d.bracketDensityPrimitive θ t ω) ℱ μ) :
    Martingale (fun t ω => (J t ω)^2 -
      ∫ s in Ioc 0 t.val, (d.progressiveRealExtension hT.le U s ω)^2 * θ s ω) ℱ μ := by
  obtain ⟨K, -, hKM, hKI, hKC, -⟩ := d.progressive_exists_finiteBracketEnergy_integral_with_actual_energy
    hT μ ℱ W hW θ hθm hθi hθn hQ hW2 (ae_of_all _ hWc) U hU hJ.integrand_memLp
  rw [hcomplete] at hKM hKI hKC
  have hJM := hJ.isMartingale (hT := hT) hW hW2 hJa
  let stop : Icc (0 : ℝ) d.T := ⟨d.T, hT.le, le_rfl⟩
  have he := d.finiteBracketIntegrals_eq_before_stop hT μ ℱ W W θ θ hW hW
    hθm hθm hθi hθi hθn hθn hQ hQ hW2 hW2 hWc hWc U J (fun t ω => K ω t) hU
    hJ hKI hJM hKM hJc (fun ω => (K ω).continuous) (fun _ => stop)
    (isStoppingTime_const ℱ _) (ae_of_all _ (fun _ _ _ => rfl))
  let A : Icc (0 : ℝ) d.T → Ω → ℝ := fun t ω =>
    ∫ s in Ioc 0 t.val, (d.progressiveRealExtension hT.le U s ω)^2 * θ s ω
  have hAa : StronglyAdapted ℱ A := by
    intro t
    convert ((hKM.stronglyAdapted t).pow 2).sub (hKC.stronglyAdapted t) using 1
    funext ω
    dsimp [A]
    ring
  refine hKC.congr (fun t => (hJa t).pow 2 |>.sub (hAa t)) ?_
  intro t
  filter_upwards [he] with ω hw
  change (K ω t)^2 - A t ω = (J t ω)^2 - A t ω
  rw [hw t t.property.2]

end LSV.OriginalLSVCoefficientValues
