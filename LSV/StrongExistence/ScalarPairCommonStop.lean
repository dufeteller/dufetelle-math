/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarMaximumItoLimit
import LSV.StrongExistence.SmallerStopIntegral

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

theorem stoppedBracketDensity_mul (f g : ℝ → Ω → ℝ)
    (τ : Ω → Icc (0 : ℝ) d.T) (r : ℝ) (ξ : Ω) :
    d.stoppedBracketDensity (fun r ξ => f r ξ*g r ξ) τ r ξ =
      d.stoppedBracketDensity f τ r ξ*d.stoppedBracketDensity g τ r ξ := by
  by_cases hr : r ≤ (τ ξ).val <;> simp [stoppedBracketDensity,hr]

include hT in
/-- At the same bounded stop both martingale factors have the product
of their stopped amplitudes as their mixed bracket density. -/
theorem scalar_pair_compensator_common_stop
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (M N : Icc (0 : ℝ) d.T → Ω → ℝ) (f g : ℝ → Ω → ℝ)
    (hMa : StronglyAdapted ℱ M) (hNa : StronglyAdapted ℱ N)
    (hMc : ∀ ξ, Continuous (M · ξ)) (hNc : ∀ ξ, Continuous (N · ξ))
    (hfm : Measurable (fun w : ℝ × Ω => f w.1 w.2))
    (hgm : Measurable (fun w : ℝ × Ω => g w.1 w.2))
    (hfi : MemLp (fun w : Ω × ℝ => f w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hgi : MemLp (fun w : Ω × ℝ => g w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hC : Martingale (fun t ξ => M t ξ*N t ξ - ∫ r in Ioc 0 t.val, f r ξ*g r ξ) ℱ μ)
    (τ : Ω → Icc (0 : ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop (Icc (0 : ℝ) d.T)))) :
    Martingale (fun t ξ => M (min t (τ ξ)) ξ*N (min t (τ ξ)) ξ -
      ∫ r in Ioc 0 t.val, d.stoppedBracketDensity f τ r ξ*d.stoppedBracketDensity g τ r ξ) ℱ μ := by
  let Ttop : Icc (0 : ℝ) d.T := ⟨d.T,hT.le,le_rfl⟩
  have htop (t : Icc (0 : ℝ) d.T) : min t Ttop = t := min_eq_left t.2.2
  have hQ : Martingale (fun t ξ => M (min t Ttop) ξ*N (min t Ttop) ξ -
      d.bracketDensityPrimitive (fun r ξ => f r ξ*g r ξ) (min t Ttop) ξ) ℱ μ := by
    simpa only [htop,bracketDensityPrimitive] using hC
  have hm := d.continuous_cross_compensator_smaller_stop hT μ ℱ hcomplete M N
    (fun r ξ => f r ξ*g r ξ) hMa hNa hMc hNc (hfm.mul hgm) (hfi.integrable_mul hgi).prod_right_ae
    (fun _ => Ttop) τ hτ (fun ξ => (τ ξ).2.2) hQ
  simpa only [bracketDensityPrimitive,stoppedBracketDensity_mul] using hm

/-- On a common stop the diffusion Lipschitz bound and the agreement on
the diagonal are inherited by the two stopped amplitudes and drifts. -/
theorem scalar_pair_stopped_generator_bounds
    (τ : Ω → Icc (0 : ℝ) d.T) (X Y : Icc (0 : ℝ) d.T → Ω → ℝ)
    (σ b : ℝ × ℝ → ℝ) (A B K : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      let t := scalarTimeClamp d.T hT.le w.2
      ∀ _ : w.2 ≤ (τ w.1).val,
        |σ (w.2,X t w.1)| ≤ A ∧ |σ (w.2,Y t w.1)| ≤ A ∧
        |b (w.2,X t w.1)| ≤ B ∧ |b (w.2,Y t w.1)| ≤ B ∧
        |σ (w.2,X t w.1)-σ (w.2,Y t w.1)| ≤ K*|X t w.1-Y t w.1|)
    (hK : 0 ≤ K) :
    let x := fun w : Ω × ℝ => X (min (scalarTimeClamp d.T hT.le w.2) (τ w.1)) w.1
    let y := fun w : Ω × ℝ => Y (min (scalarTimeClamp d.T hT.le w.2) (τ w.1)) w.1
    let S := fun p (w : Ω × ℝ) => d.stoppedBracketDensity
      (fun r ξ => σ (r,p (scalarTimeClamp d.T hT.le r) ξ)) τ w.2 w.1
    let B₀ := fun p (w : Ω × ℝ) => d.stoppedBracketDensity
      (fun r ξ => b (r,p (scalarTimeClamp d.T hT.le r) ξ)) τ w.2 w.1
    ∀ᵐ w ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      |S X w| ≤ A ∧ |S Y w| ≤ A ∧ |B₀ X w| ≤ B ∧ |B₀ Y w| ≤ B ∧
      |S X w-S Y w| ≤ K*|x w-y w| ∧ (x w=y w → B₀ X w=B₀ Y w) ∧ (x w=y w → S X w=S Y w) := by
  intro x y S B₀
  filter_upwards [h,Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := d.T)))] with w hw ht
  by_cases hs : w.2 ≤ (τ w.1).val
  · have hmin : min (scalarTimeClamp d.T hT.le w.2) (τ w.1) = scalarTimeClamp d.T hT.le w.2 := by
      apply min_eq_left
      change (scalarTimeClamp d.T hT.le w.2).val ≤ (τ w.1).val
      rwa [scalarTimeClamp_value d.T hT.le w.2 ⟨ht.1.le,ht.2⟩]
    simp only [x,y,S,B₀,stoppedBracketDensity,hs,indicator_of_mem,mem_Iic,hmin]
    exact ⟨(hw hs).1,(hw hs).2.1,(hw hs).2.2.1,(hw hs).2.2.2.1,(hw hs).2.2.2.2,
      (fun e => congrArg (fun z => b (w.2,z)) e),(fun e => congrArg (fun z => σ (w.2,z)) e)⟩
  · have hs' : w.2 ∉ Iic (τ w.1).val := hs
    simp only [S,B₀,stoppedBracketDensity,indicator_of_notMem hs',abs_zero,sub_self]
    exact ⟨hA,hA,hB,hB,mul_nonneg hK (abs_nonneg _),fun _ => trivial,fun _ => trivial⟩

/-- The expected equation of the maximum at a common stop, with the
original coefficients before that stop. The input pair consists of
the bounded states and finite martingales on this localization. -/
theorem scalar_maximum_expected_ito_common_stop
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
    (hPX : P.diff = d.stoppedBracketDensity (fun r ξ => σ (r,X (scalarTimeClamp d.T hT.le r) ξ)) τ)
    (hQY : Q.diff = d.stoppedBracketDensity (fun r ξ => σ (r,Y (scalarTimeClamp d.T hT.le r) ξ)) τ)
    (hPb : P.drift = d.stoppedBracketDensity (fun r ξ => b (r,X (scalarTimeClamp d.T hT.le r) ξ)) τ)
    (hQc : Q.drift = d.stoppedBracketDensity (fun r ξ => b (r,Y (scalarTimeClamp d.T hT.le r) ξ)) τ)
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
  have he := scalarMaximum_expected_ito_bounded_pair hT.le μ ℱ R L hR hL P Q hPQ s t hst φ hφ hφc
    A B K (by simpa only [hX,hY,hPX,hQY,hPb,hQc] using hc)
  dsimp only at he
  rw [hX,hY] at he
  change _ = _ at he
  rw [he]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := s.val) (b := t.val)))] with w hw
  by_cases hs : w.2 ≤ (τ w.1).val
  · have hmin : min (scalarTimeClamp d.T hT.le w.2) (τ w.1) = scalarTimeClamp d.T hT.le w.2 := by
      apply min_eq_left
      change (scalarTimeClamp d.T hT.le w.2).val ≤ (τ w.1).val
      rwa [scalarTimeClamp_value d.T hT.le w.2 ⟨s.2.1.trans hw.1.le,hw.2.trans t.2.2⟩]
    simp only [hmin,hPX,hQY,hPb,hQc,stoppedBracketDensity,hs,indicator_of_mem,mem_Iic,if_true,u,M]
    split_ifs with h
    · rw [max_eq_left h]
      ring
    · rw [max_eq_right (le_of_not_ge h)]
      ring
  · have hn : w.2 ∉ Iic (τ w.1).val := hs
    simp only [hPX,hQY,hPb,hQc,stoppedBracketDensity,indicator_of_notMem hn,ite_self,
      hs,if_false,mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div,add_zero]

end LSV.OriginalLSVCoefficientValues
