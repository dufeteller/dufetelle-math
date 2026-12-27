/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.LocalScalarPairCompensator

/-! The bounded data for the expected Itô identity are obtained from
the genuine factor equation on a common smaller stopping time. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} [Fact (0 ≤ d.T)]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}

/-- A local Brownian integral is a finite bracket integral at every stop
where its conductor is bounded before the stop. This uses the original
integral by uniqueness of the stopped piece. -/
theorem finite_scalar_integral_at_bounded_stop
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (W p : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ ξ, Continuous (W · ξ))
    (hp : IsStronglyProgressive ℱ p) (J : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le p) J)
    (τ : Ω → Icc (0 : ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop (Icc (0 : ℝ) d.T))))
    (A : ℝ) (hA : 0 ≤ A)
    (hbd : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      z.2 ≤ (τ z.1).val → |d.progressiveRealExtension hT.le p z.2 z.1| ≤ A) :
    let V := fun t ξ => W (min t (τ ξ)) ξ
    let M := fun t ξ => J ξ (min t (τ ξ))
    let θ := d.stoppedBracketDensity (fun _ _ => 1) τ
    let S := d.stoppedBracketDensity (d.progressiveRealExtension hT.le p) τ
    Martingale M ℱ μ ∧ d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ V θ
      (d.progressiveRealExtension hT.le p) M ∧
      Martingale (fun t ξ => (M t ξ)^2-∫ r in Ioc 0 t.val,(S r ξ)^2) ℱ μ := by
  intro V M θ S
  let F := d.progressiveRealExtension hT.le p
  let ν := μ.prod (volume.restrict (Ioc 0 d.T))
  have hτm := d.finite_stoppingTime_measurable ℱ τ hτ
  obtain ⟨hVM,hV₂,hθi,hVQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ W hW.martingale
    hW.square_martingale hW.memLp_two hWc τ hτ
  have hθm := d.stoppedBracketDensity_measurable (fun _ _ => 1) measurable_const τ hτm
  have hFm := d.progressiveRealExtension_measurable hT.le ℱ p hp
  have hθ₀ (s : ℝ) (ξ : Ω) : 0 ≤ θ s ξ := by
    by_cases h : s ≤ (τ ξ).val <;> simp [θ,stoppedBracketDensity,h]
  have hθn : ∀ᵐ z : Ω × ℝ ∂ν, 0 ≤ θ z.2 z.1 := ae_of_all _ (fun z => hθ₀ _ _)
  have he (s : ℝ) (ξ : Ω) : F s ξ ^ 2 * θ s ξ = (S s ξ)^2 := by
    by_cases h : s ≤ (τ ξ).val <;> simp [F,θ,S,stoppedBracketDensity,h]
  have hI : Integrable (fun z : Ω × ℝ => F z.2 z.1 ^ 2 * θ z.2 z.1) ν := by
    refine (integrable_const (A^2)).mono'
      (((hFm.pow_const 2).mul hθm).comp measurable_swap).aestronglyMeasurable ?_
    filter_upwards [hbd] with z hz
    change ‖F z.2 z.1 ^ 2 * θ z.2 z.1‖ ≤ _
    rw [he,Real.norm_of_nonneg (sq_nonneg _)]
    by_cases h : z.2 ≤ (τ z.1).val
    · simpa only [S,stoppedBracketDensity,indicator_of_mem (show z.2 ∈ Iic (τ z.1).val from h),sq_abs]
        using pow_le_pow_left₀ (abs_nonneg _) (hz h) 2
    · simpa only [S,stoppedBracketDensity,indicator_of_notMem (show z.2 ∉ Iic (τ z.1).val from h),
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg A
  have hE := d.bracketEnergy_memLp_of_integrable_square μ θ F hθm hFm hθn hI
  obtain ⟨B,hBm,hBM,hBI,hBQ,_⟩ := d.progressive_exists_finiteBracketEnergy_integral_with_actual_energy
    hT μ ℱ V hVM θ hθm hθi hθn hVQ hV₂
    (ae_of_all _ (fun ξ => (hWc ξ).comp (continuous_id.min continuous_const))) p hp hE
  rw [hc] at hBM hBI hBQ
  have hPiece : d.LocalizedBracketIntegralPiece hT.le μ ℱ W F (fun _ _ => 1) τ B :=
    ⟨hVM,hV₂,hθi,hVQ,hBm,hBM,hBI,hBQ⟩
  have hEq := hJ.eq_stopped_piece (hT := hT) hPiece hτ hW.martingale hW.square_martingale
    hW.memLp_two hWc hp
  let : Nonempty (Icc (0 : ℝ) d.T) := ⟨⟨0,le_rfl,hT.le⟩⟩
  have hMa : StronglyAdapted ℱ M := by
    convert hJ.stronglyAdapted.stoppedProcess (fun ξ => (J ξ).continuous) hτ using 1
    funext t ξ
    unfold stoppedProcess
    rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hMe (t : Icc (0 : ℝ) d.T) : (fun ξ => B ξ t) =ᵐ[μ] M t :=
    hEq.mono (fun _ hx => (hx t).symm)
  have hMM := hBM.congr hMa hMe
  refine ⟨hMM,hBI.congr_integral hMe,?_⟩
  have hBQ' : Martingale (fun t ξ => (B ξ t)^2-∫ r in Ioc 0 t.val,(S r ξ)^2) ℱ μ := by
    convert hBQ using 1
    funext t ξ
    change (B ξ t)^2 - (∫ r in Ioc 0 t.val,(S r ξ)^2) =
      (B ξ t)^2 - (∫ r in Ioc 0 t.val,F r ξ ^ 2*θ r ξ)
    simp_rw [he]
  have hCompA (t : Icc (0 : ℝ) d.T) :
      StronglyMeasurable[ℱ t] (fun ξ => ∫ r in Ioc 0 t.val,(S r ξ)^2) := by
    have hh := (hBM.stronglyAdapted t).pow 2 |>.sub (hBQ'.stronglyAdapted t)
    convert hh using 1
    funext ξ
    change (∫ r in Ioc 0 t.val,(S r ξ)^2) = (B ξ t)^2 - ((B ξ t)^2-∫ r in Ioc 0 t.val,(S r ξ)^2)
    ring
  exact hBQ'.congr (fun t => ((hMa t).pow 2).sub (hCompA t))
    (fun t => (hMe t).mono (fun ξ hx => by
      change B ξ t = M t ξ at hx
      dsimp only
      rw [hx]))

omit [Fact (0 ≤ d.T)] in
/-- A stopped continuous state with bounded drift and bracket density gives
the data for the expected Itô identity. The martingale may be driven by
several noises. Its diffusion representative is the square root of its
scalar bracket density. -/
theorem exists_stopped_expected_ito_data
    (X : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hXa : StronglyAdapted ℱ (fun t ξ => X ξ t))
    (τ : Ω → Icc (0 : ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop (Icc (0 : ℝ) d.T))))
    (M : Icc (0 : ℝ) d.T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hMc : ∀ᵐ ξ ∂μ, Continuous (M · ξ))
    (B D : ℝ → Ω → ℝ)
    (hBm : Measurable (fun z : Ω × ℝ => B z.2 z.1))
    (hDm : Measurable (fun z : Ω × ℝ => D z.2 z.1))
    (hD₂ : Martingale (fun t ξ => (M t ξ)^2-∫ r in Ioc 0 t.val,(D r ξ)^2) ℱ μ)
    (hE : ∀ᵐ ξ ∂μ, ∀ t, X ξ (min t (τ ξ)) = X ξ ⟨0,le_rfl,hT.le⟩+M t ξ+
      ∫ r in Ioc 0 t.val, B r ξ)
    (R L A : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hS : ∀ᵐ ξ ∂μ, ∀ t, |X ξ (min t (τ ξ))| ≤ R)
    (hB : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      |B z.2 z.1| ≤ L ∧ |D z.2 z.1| ≤ A) :
    ∃ Q : BoundedScalarItoData μ ℱ (2*R+L*d.T) L,
      Q.state = (fun t ξ => X ξ (min t (τ ξ))) ∧ Q.mart = M ∧ Q.drift = B ∧ Q.diff = D := by
  let S := fun t ξ => X ξ (min t (τ ξ))
  let ν := μ.prod (volume.restrict (Ioc 0 d.T))
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have ht₀ (ξ : Ω) : min t₀ (τ ξ) = t₀ := min_eq_left (τ ξ).2.1
  let : Nonempty (Icc (0 : ℝ) d.T) := ⟨t₀⟩
  have hτm := d.finite_stoppingTime_measurable ℱ τ hτ
  have hSm : Measurable (fun w : Icc (0 : ℝ) d.T × Ω => S w.1 w.2) := by
    have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2
      (fun t => ((hXa t).mono (ℱ.le t)).measurable)
    have he : Continuous (Function.uncurry (fun (f : C(Icc (0 : ℝ) d.T,ℝ)) (t : Icc (0 : ℝ) d.T) => f t)) :=
      continuous_eval
    exact he.measurable.comp ((hXm.comp measurable_snd).prodMk
      (measurable_fst.min (hτm.comp measurable_snd)))
  have hSa : StronglyAdapted ℱ S := by
    convert hXa.stoppedProcess (fun ξ => (X ξ).continuous) hτ using 1
    funext t ξ
    unfold stoppedProcess
    rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hBi : Integrable (fun z : Ω × ℝ => B z.2 z.1) ν :=
    (integrable_const L).mono' hBm.aestronglyMeasurable (hB.mono (fun _ hz => by simpa only [Real.norm_eq_abs] using hz.1))
  have hDi : MemLp (fun z : Ω × ℝ => D z.2 z.1) 2 ν :=
    MemLp.of_bound hDm.aestronglyMeasurable A (hB.mono (fun _ hz => by simpa only [Real.norm_eq_abs] using hz.2))
  have hI : ∀ᵐ ξ ∂μ, ∀ u v : Icc (0 : ℝ) d.T, u ≤ v →
      |(∫ r in Ioc 0 v.val, B r ξ)-(∫ r in Ioc 0 u.val, B r ξ)| ≤ L*(v.val-u.val) := by
    filter_upwards [hBi.prod_right_ae,(Measure.ae_ae_of_ae_prod hB).mono (fun ξ hξ =>
      hξ.mono (fun r hr => hr.1))] with ξ hξ hbξ u v huv
    have hsub (t : Icc (0 : ℝ) d.T) : Ioc (0 : ℝ) t.val ⊆ Ioc 0 d.T :=
      Ioc_subset_Ioc le_rfl t.2.2
    have hInt (t : Icc (0 : ℝ) d.T) : IntervalIntegrable (B · ξ) volume 0 t.val :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1).mpr
        ((show IntegrableOn (B · ξ) (Ioc 0 d.T) (volume : Measure ℝ) from hξ).mono_set (hsub t))
    rw [← intervalIntegral.integral_of_le v.2.1, ← intervalIntegral.integral_of_le u.2.1,
      intervalIntegral.integral_interval_sub_left (hInt v) (hInt u)]
    have hb' : ∀ᵐ r ∂volume.restrict (uIoc u.val v.val), ‖B r ξ‖ ≤ L := by
      rw [uIoc_of_le (show u.val ≤ v.val from huv)]
      simpa only [Real.norm_eq_abs] using
        (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc u.2.1 v.2.2) hbξ)
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      ((ae_restrict_iff' measurableSet_uIoc).mp hb')
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (show u.val ≤ v.val from huv))] using hh
  refine ⟨⟨S,M,B,D,hSa,hSm,ae_of_all _ (fun ξ => (X ξ).continuous.comp (continuous_id.min continuous_const)),
    hMc,hM,?_,?_,?_,hBm,hDm,hBi,hDi,hD₂⟩,rfl,rfl,rfl,rfl⟩
  · filter_upwards [hS,hE,hI] with ξ hx he hi t
    have ht : |∫ r in Ioc 0 t.val, B r ξ| ≤ L*t.val := by
      simpa only [t₀,Ioc_self,Measure.restrict_empty,integral_zero_measure,sub_zero] using
        hi t₀ t t.2.1
    have hM' : M t ξ = S t ξ-X ξ t₀-(∫ r in Ioc 0 t.val, B r ξ) := by linarith only [he t]
    have h₀ : |X ξ t₀| ≤ R := by simpa only [S,ht₀] using hx t₀
    refine ⟨(hx t).trans (by nlinarith),?_⟩
    rw [hM']
    exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
      (by nlinarith [hx t,h₀,ht,mul_le_mul_of_nonneg_left t.2.2 hL]))
  · filter_upwards [hE] with ξ he u v
    linarith only [he u,he v]
  · filter_upwards [hE,hI] with ξ he hi u v huv
    have hd : (S v ξ-S u ξ)-(M v ξ-M u ξ) =
      (∫ r in Ioc 0 v.val, B r ξ)-(∫ r in Ioc 0 u.val, B r ξ) := by linarith only [he u,he v]
    rw [hd]
    exact hi u v huv


/-- Stopping a factor equation gives the bounded state, martingale,
drift and diffusion required by the common-stop maximum identity. -/
theorem exists_scalar_stopped_ito_data
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (W p : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ ξ, Continuous (W · ξ))
    (hp : IsStronglyProgressive ℱ p)
    (X J : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hXa : StronglyAdapted ℱ (fun t ξ => X ξ t))
    (b : ℝ → Ω → ℝ) (hbm : Measurable (fun z : ℝ × Ω => b z.1 z.2))
    (hX : ∀ᵐ ξ ∂μ, ∀ t, X ξ t = X ξ ⟨0,le_rfl,hT.le⟩ + J ξ t +
      ∫ r in Ioc 0 t.val, b r ξ)
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le p) J)
    (τ : Ω → Icc (0 : ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop (Icc (0 : ℝ) d.T))))
    (R L A : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hS : ∀ᵐ ξ ∂μ, ∀ t, |X ξ (min t (τ ξ))| ≤ R)
    (hbd : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      z.2 ≤ (τ z.1).val → |b z.2 z.1| ≤ L ∧
        |d.progressiveRealExtension hT.le p z.2 z.1| ≤ A) :
    ∃ Q : BoundedScalarItoData μ ℱ (2*R+L*d.T) L,
      Q.state = (fun t ξ => X ξ (min t (τ ξ))) ∧
      Q.mart = (fun t ξ => J ξ (min t (τ ξ))) ∧
      Q.drift = d.stoppedBracketDensity b τ ∧
      Q.diff = d.stoppedBracketDensity (d.progressiveRealExtension hT.le p) τ := by
  let S := fun t ξ => X ξ (min t (τ ξ))
  let M := fun t ξ => J ξ (min t (τ ξ))
  let B := d.stoppedBracketDensity b τ
  let D := d.stoppedBracketDensity (d.progressiveRealExtension hT.le p) τ
  let ν := μ.prod (volume.restrict (Ioc 0 d.T))
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have hτm := d.finite_stoppingTime_measurable ℱ τ hτ
  have hBm : Measurable (fun z : Ω × ℝ => B z.2 z.1) :=
    (d.stoppedBracketDensity_measurable b hbm τ hτm).comp measurable_swap
  have hDm : Measurable (fun z : Ω × ℝ => D z.2 z.1) :=
    (d.stoppedBracketDensity_measurable _ (d.progressiveRealExtension_measurable hT.le ℱ p hp) τ hτm).comp
      measurable_swap
  have hB : ∀ᵐ z : Ω × ℝ ∂ν, |B z.2 z.1| ≤ L ∧ |D z.2 z.1| ≤ A := by
    filter_upwards [hbd] with z hz
    by_cases hz' : z.2 ≤ (τ z.1).val
    · simpa only [B,D,stoppedBracketDensity,indicator_of_mem (show z.2 ∈ Iic (τ z.1).val from hz')] using hz hz'
    · simpa only [B,D,stoppedBracketDensity,indicator_of_notMem (show z.2 ∉ Iic (τ z.1).val from hz'),
        abs_zero] using And.intro hL hA
  obtain ⟨hM,_,hD₂⟩ := d.finite_scalar_integral_at_bounded_stop (hT := hT) hc W p hW hWc hp J hJ τ hτ A hA
    (hbd.mono (fun _ h hz => (h hz).2))
  have hE : ∀ᵐ ξ ∂μ, ∀ t, S t ξ = X ξ t₀+M t ξ+∫ r in Ioc 0 t.val, B r ξ := by
    filter_upwards [hX] with ξ hξ t
    change X ξ (min t (τ ξ)) = X ξ t₀ + J ξ (min t (τ ξ)) +
      d.bracketDensityPrimitive B t ξ
    rw [d.stoppedBracketDensity_primitive]
    exact hξ _
  exact exists_stopped_expected_ito_data (hT := hT) X hXa τ hτ M hM
    (ae_of_all _ (fun ξ => (J ξ).continuous.comp (continuous_id.min continuous_const)))
    B D hBm hDm hD₂ hE R L A hR hL hS hB

end LSV.OriginalLSVCoefficientValues
