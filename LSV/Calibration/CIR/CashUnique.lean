/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CashDifference
import LSV.Calibration.CIR.BandZero

/-!
# Comparison at a common factor from localized shrinking-band bounds
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.Calibration.CIR
noncomputable section

open ProbabilityTheory OriginalLSVCoefficientValues
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

theorem cash_unique
    [Fact (0 ≤ d.T)] {Ω : Type*} [MeasurableSpace Ω]
    (c : TwoDriverScalarCoefficients) (hz : ∀ w, c.drift w = 0) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t o => X o t)) (hYa : StronglyAdapted ℱ (fun t o => Y o t))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ o, Continuous (B · o)) (hUc : ∀ o, Continuous (U · o))
    (hBU : Martingale (fun t o => B t o * U t o) ℱ μ)
    (hX : d.HasTwoDriverCoordinate hT.le c (fun z => exp z.1) μ ℱ X B U)
    (hY : d.HasTwoDriverCoordinate hT.le c (fun z => exp z.1) μ ℱ Y B U)
    (hinit : ∀ᵐ o ∂μ, X o ⟨0, le_rfl, hT.le⟩ = Y o ⟨0, le_rfl, hT.le⟩)
    (hfactor : ∀ᵐ o ∂μ, ∀ t, (X o t).2 = (Y o t).2)
    (χ : ℕ → Ω → Icc (0 : ℝ) d.T)
    (hχ : ∀ n, IsStoppingTime ℱ (fun o => (χ n o : WithTop (Icc (0 : ℝ) d.T))))
    (hχm : ∀ᵐ o ∂μ, Monotone (χ · o))
    (hχe : ∀ᵐ o ∂μ, ∃ N : ℕ, ∀ n ≥ N, (χ n o).val = d.T)
    (hχX : ∀ n o, χ n o ≤ planarPathExit d.T hT.le (n + 1 : ℝ) (X o))
    (hχY : ∀ n o, χ n o ≤ planarPathExit d.T hT.le (n + 1 : ℝ) (Y o))
    (hbudget :
      let a := fun (t : Icc (0 : ℝ) d.T) z => c.diffusion₁ (t.val,z)
      let b := fun (t : Icc (0 : ℝ) d.T) z => c.diffusion₂ (t.val,z)
      ∀ (n : ℕ) (s t : Icc (0 : ℝ) d.T), 0 < s.val → s ≤ t →
      ∀ η > 0, ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ∃ g : Ω × ℝ → ℝ,
        let ν := μ.prod (volume.restrict (Ioc s.val t.val))
        Integrable g ν ∧ (∫ w, g w ∂ν) ≤ η*ε ∧ ∀ᵐ w ∂ν, 0 ≤ g w ∧
          (w.2 ≤ (χ n w.1).val →
            let u := scalarTimeClamp d.T hT.le w.2
            |exp (X w.1 u).1 - exp (Y w.1 u).1| ≤ ε →
              (a u (X w.1 u) - a u (Y w.1 u))^2 + (b u (X w.1 u) - b u (Y w.1 u))^2 ≤ g w)) :
    X =ᵐ[μ] Y := by
  obtain ⟨τ, hτ, -, hτend, hle, hQ⟩ := cash_difference (hT := hT) c hz μ ℱ hc X Y hXa hYa
    B U hB hU hBc hUc hBU hX hY hinit χ hχ hχm hχe
  have hz (n : ℕ) : ∀ᵐ o ∂μ, ∀ t,
      Real.exp (X o (min t (τ n o))).1 - Real.exp (Y o (min t (τ n o))).1 = 0 := by
    obtain ⟨hqm, hqi, hM, hMQ⟩ := hQ n
    refine BandTest.difference_zero d hT.le μ ℱ _ _ hM hMQ hqm hqi ?_
      (2 * Real.exp (n + 1 : ℝ)) (by positivity) ?_ ?_ ?_
    · intro o
      exact (((Real.continuous_exp.comp continuous_fst).comp (X o).continuous).sub
        ((Real.continuous_exp.comp continuous_fst).comp (Y o).continuous)).comp
        (continuous_id.min continuous_const)
    · filter_upwards [hinit] with o hi t
      exact WholeSpaceDensityCurve.stopped_exponential_difference_bounded hT.le _ (X o) (Y o) hi (τ n o)
        ((hle n o).trans (hχX n o)) ((hle n o).trans (hχY n o)) t
    · filter_upwards [hinit] with o hi
      rw [min_eq_left (show (⟨0, le_rfl, hT.le⟩ : Icc (0 : ℝ) d.T) ≤ τ n o from (τ n o).property.1), hi, sub_self]
    · intro s t hs hst η hη
      obtain ⟨ε,hε,hε',G,hGi,hi,hG⟩ := hbudget n s t hs hst η hη
      refine ⟨ε,hε,hε',G,hGi,hi,?_⟩
      have hr : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc s.val t.val)), w.2 ∈ Ioc s.val t.val :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hr, hG] with w hw ⟨hG₀, hGb⟩
      let u := scalarTimeClamp d.T hT.le w.2
      have huv : u.val = w.2 := scalarTimeClamp_value d.T hT.le w.2
        ⟨s.property.1.trans hw.1.le, hw.2.trans t.property.2⟩
      by_cases halive : w.2 ∈ Iic (τ n w.1).val
      · have hmin : min u (τ n w.1) = u := by
          apply min_eq_left
          change u.val ≤ (τ n w.1).val
          rwa [huv]
        have hcap : w.2 ≤ (χ n w.1).val := (show w.2 ≤ (τ n w.1).val from halive).trans (hle n w.1)
        refine ⟨hG₀,indicator_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) _, ?_⟩
        rw [show min (scalarTimeClamp d.T hT.le w.2) (τ n w.1) = scalarTimeClamp d.T hT.le w.2 from hmin]
        simpa only [stoppedBracketDensity, indicator_of_mem halive] using hGb hcap
      · simp only [stoppedBracketDensity, indicator_of_notMem halive]
        exact ⟨hG₀,le_rfl,fun _ => hG₀⟩
  filter_upwards [ae_all_iff.2 hz, hτend, hfactor] with o ho hoend hofactor
  obtain ⟨N, hN⟩ := hoend
  apply ContinuousMap.ext
  intro t
  have ht : t ≤ τ N o := by change t.val ≤ (τ N o).val; rw [hN N le_rfl]; exact t.property.2
  have he := ho N t
  rw [min_eq_left ht] at he
  exact Prod.ext (Real.exp_injective (sub_eq_zero.mp he)) (hofactor t)

end
end LSV.Calibration.CIR
