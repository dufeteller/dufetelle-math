/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarPairCommonStop

/-! Continuity and compensator transport when the two scalar coordinates
are stopped at the same bounded stopping time. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}

/-- The expected equation of the maximum at a common stop, with the
original coefficients before that stop. The coefficient identities
only need to hold almost everywhere in probability and time. -/
theorem scalar_maximum_expected_ito_common_stop_ae
    (τ : Ω → Icc (0 : ℝ) d.T) (X Y : Icc (0 : ℝ) d.T → Ω → ℝ)
    (σ b : ℝ × ℝ → ℝ) (A B K : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (h : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      let t := scalarTimeClamp d.T hT.le w.2
      ∀ _ : w.2 ≤ (τ w.1).val,
        |σ (w.2,X t w.1)| ≤ A ∧ |σ (w.2,Y t w.1)| ≤ A ∧
        |b (w.2,X t w.1)| ≤ B ∧ |b (w.2,Y t w.1)| ≤ B ∧
        |σ (w.2,X t w.1)-σ (w.2,Y t w.1)| ≤ K*|X t w.1-Y t w.1|)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (P Q : BoundedScalarItoData μ ℱ R L)
    (hX : P.state = fun t ξ => X (min t (τ ξ)) ξ)
    (hY : Q.state = fun t ξ => Y (min t (τ ξ)) ξ)
    (hFields : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      P.diff w.2 w.1 = d.stoppedBracketDensity
          (fun r ξ => σ (r,X (scalarTimeClamp d.T hT.le r) ξ)) τ w.2 w.1 ∧
      Q.diff w.2 w.1 = d.stoppedBracketDensity
          (fun r ξ => σ (r,Y (scalarTimeClamp d.T hT.le r) ξ)) τ w.2 w.1 ∧
      P.drift w.2 w.1 = d.stoppedBracketDensity
          (fun r ξ => b (r,X (scalarTimeClamp d.T hT.le r) ξ)) τ w.2 w.1 ∧
      Q.drift w.2 w.1 = d.stoppedBracketDensity
          (fun r ξ => b (r,Y (scalarTimeClamp d.T hT.le r) ξ)) τ w.2 w.1)
    (hPQ : Martingale (fun t ξ => P.mart t ξ*Q.mart t ξ -
      ∫ r in Ioc 0 t.val, P.diff r ξ*Q.diff r ξ) ℱ μ)
    (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    let M := fun t ξ => max (X t ξ) (Y t ξ)
    let u := fun w : Ω × ℝ => M (scalarTimeClamp d.T hT.le w.2) w.1
    (∫ ξ, φ (M (min t (τ ξ)) ξ) ∂μ)-(∫ ξ, φ (M (min s (τ ξ)) ξ) ∂μ) =
      ∫ w : Ω × ℝ, (if w.2 ≤ (τ w.1).val then
        b (w.2,u w)*deriv φ (u w) + σ (w.2,u w)^2*deriv (deriv φ) (u w)/2 else 0)
          ∂μ.prod (volume.restrict (Ioc s.val t.val)) := by
  intro M u
  let ν := μ.prod (volume.restrict (Ioc s.val t.val))
  have hν : ν ≤ μ.prod (volume.restrict (Ioc 0 d.T)) :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioc_subset_Ioc s.2.1 t.2.2) le_rfl)
  have hc := (d.scalar_pair_stopped_generator_bounds (hT := hT) τ X Y σ b A B K hA hB h hK).filter_mono (ae_mono hν)
  have hf := hFields.filter_mono (ae_mono hν)
  have he := scalarMaximum_expected_ito_bounded_pair hT.le μ ℱ R L hR hL P Q hPQ s t hst φ hφ hφc
    A B K (by
      filter_upwards [hc,hf] with w hw hf
      simpa only [hX,hY,hf.1,hf.2.1,hf.2.2.1,hf.2.2.2] using hw)
  dsimp only at he
  rw [hX,hY] at he
  change _ = _ at he
  rw [he]
  apply integral_congr_ae
  filter_upwards [hf,Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := s.val) (b := t.val)))] with w hfw hw
  rw [hfw.1,hfw.2.1,hfw.2.2.1,hfw.2.2.2]
  by_cases hs : w.2 ≤ (τ w.1).val
  · have hmin : min (scalarTimeClamp d.T hT.le w.2) (τ w.1) = scalarTimeClamp d.T hT.le w.2 := by
      apply min_eq_left
      change (scalarTimeClamp d.T hT.le w.2).val ≤ (τ w.1).val
      rwa [scalarTimeClamp_value d.T hT.le w.2 ⟨s.2.1.trans hw.1.le,hw.2.trans t.2.2⟩]
    simp only [hmin,stoppedBracketDensity,hs,indicator_of_mem,mem_Iic,if_true,u,M]
    split_ifs with h
    · rw [max_eq_left h]
      ring
    · rw [max_eq_right (le_of_not_ge h)]
      ring
  · have hn : w.2 ∉ Iic (τ w.1).val := hs
    simp only [stoppedBracketDensity,indicator_of_notMem hn,ite_self,
      hs,if_false,mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div,add_zero]

end LSV.OriginalLSVCoefficientValues
