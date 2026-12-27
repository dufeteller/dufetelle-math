/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarPairCommonStop
import LSV.StrongExistence.ScalarMaximumForwardComparison

/-! Removing common stops for the expected maximum equation when
the scalar coefficients are globally bounded. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV

/-- Exhaustion of the stopped expected identities gives the weak
equation of the maximum for bounded coefficients. The stopping times
can depend on both paths. -/
theorem scalar_maximum_weak_equation_of_stopped_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 ≤ T)
    (X Y : Ω → C(Icc (0 : ℝ) T,ℝ)) (hX : Measurable X) (hY : Measurable Y)
    (σ b : ℝ × ℝ → ℝ) (hσ : Measurable σ) (hb : Measurable b)
    (A B : ℝ) (hBound : ∀ t ∈ Icc 0 T, ∀ x, |σ (t,x)| ≤ A ∧ |b (t,x)| ≤ B)
    (τ : ℕ → Ω → Icc (0 : ℝ) T) (hτm : ∀ n, Measurable (τ n))
    (hτ : ∀ᵐ ξ ∂μ, Tendsto (fun n => τ n ξ) atTop (𝓝 (⟨T,hT,le_rfl⟩ : Icc (0 : ℝ) T))) :
    let Z := scalarMaximumPath X Y
    let G := fun (φ : ℝ → ℝ) (w : Ω × ℝ) =>
      let x := Z w.1 (scalarTimeClamp T hT w.2)
      b (w.2,x)*deriv φ x+σ (w.2,x)^2*deriv (deriv φ) x/2
    (∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t : Icc (0 : ℝ) T, ∀ n : ℕ,
      (∫ ξ, φ (Z ξ (min t (τ n ξ))) ∂μ) -
        (∫ ξ, φ (Z ξ ⟨0,le_rfl,hT⟩) ∂μ) =
      ∫ w : Ω × ℝ, (if w.2 ≤ (τ n w.1).val then G φ w else 0)
        ∂μ.prod (volume.restrict (Ioc 0 t.val))) →
    HasScalarWeakEquationWithDrift
      (scalarProcessMarginal μ hT (scalarMaximumPath_measurable hX hY))
      (fun z => (σ z)^2) b T := by
  intro Z G hStop φ hφ hk t ht
  let s : Icc (0 : ℝ) T := ⟨t,ht⟩
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  let ν := μ.prod (volume.restrict (Ioc 0 t))
  have hZm : Measurable Z := scalarMaximumPath_measurable hX hY
  have heval : Continuous (Function.uncurry (fun (f : C(Icc (0 : ℝ) T,ℝ)) (u : Icc (0 : ℝ) T) => f u)) :=
    continuous_eval
  have hM : Measurable (fun w : Ω × ℝ => Z w.1 (scalarTimeClamp T hT w.2)) :=
    heval.measurable.comp ((hZm.comp measurable_fst).prodMk
      ((scalarTimeClamp T hT).continuous.measurable.comp measurable_snd))
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hd : ContDiff ℝ 1 (deriv φ) := ContDiff.deriv' (n := 1) hφ₂
  have hdd : Continuous (deriv (deriv φ)) := hd.continuous_deriv (by norm_num)
  let F := fun w : ℝ × ℝ => b w*deriv φ w.2+σ w^2*deriv (deriv φ) w.2/2
  have hF : Measurable F :=
    (hb.mul (hd.continuous.measurable.comp measurable_snd)).add
      (((hσ.pow_const 2).mul (hdd.measurable.comp measurable_snd)).div_const 2)
  have hGm : Measurable (G φ) := hF.comp (measurable_snd.prodMk hM)
  obtain ⟨C,hC⟩ := hd.continuous.bounded_above_of_compact_support hk.deriv
  obtain ⟨D,hD⟩ := hdd.bounded_above_of_compact_support hk.deriv.deriv
  have hTime : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ∈ Ioc 0 t :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hi : Integrable (G φ) ν := by
    refine (integrable_const (B*C+A^2*D/2)).mono' hGm.aestronglyMeasurable ?_
    filter_upwards [hTime] with w hw
    obtain ⟨hσ₀,hb₀⟩ := hBound w.2 ⟨hw.1.le,hw.2.trans ht.2⟩ (Z w.1 (scalarTimeClamp T hT w.2))
    have hσ₂ := pow_le_pow_left₀ (abs_nonneg _) hσ₀ 2
    rw [sq_abs] at hσ₂
    dsimp only [G]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_div,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    norm_num
    exact add_le_add (mul_le_mul hb₀ (hC _) (abs_nonneg _) ((abs_nonneg _).trans hb₀))
      (div_le_div_of_nonneg_right (mul_le_mul hσ₂ (hD _) (abs_nonneg _) (sq_nonneg _)) (by norm_num))
  have he : Tendsto (fun n => ∫ ξ, φ (Z ξ (min s (τ n ξ))) ∂μ) atTop
      (𝓝 (∫ ξ, φ (Z ξ s) ∂μ)) := by
    obtain ⟨K,hK⟩ := hφ.continuous.bounded_above_of_compact_support hk
    apply tendsto_integral_of_dominated_convergence (fun _ => K)
    · intro n
      exact (hφ.continuous.measurable.comp (heval.measurable.comp
        (hZm.prodMk (measurable_const.min (hτm n))))).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => ae_of_all _ (fun ξ => hK _)
    · filter_upwards [hτ] with ξ hξ
      have hh := (continuous_const.min continuous_id : Continuous (fun u : Icc (0 : ℝ) T => min s u)).continuousAt.tendsto.comp hξ
      have ht' : min s (⟨T,hT,le_rfl⟩ : Icc (0 : ℝ) T) = s := min_eq_left ht.2
      rw [ht'] at hh
      exact ((hφ.continuous.comp (Z ξ).continuous).continuousAt.tendsto).comp hh
  let E := fun n (w : Ω × ℝ) => if w.2 ≤ (τ n w.1).val then G φ w else 0
  have hl : Tendsto (fun n => ∫ w, E n w ∂ν) atTop (𝓝 (∫ w, G φ w ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun w => ‖G φ w‖)
    · intro n
      exact (hGm.ite (measurableSet_le measurable_snd
        (measurable_subtype_coe.comp ((hτm n).comp measurable_fst))) measurable_const).aestronglyMeasurable
    · exact hi.norm
    · intro n
      exact ae_of_all _ (fun w => by dsimp [E]; split <;> simp)
    · have hlt : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) t)), r < T := by
        have hle : volume.restrict (Ioc 0 t) ≤ (volume : Measure ℝ) := Measure.restrict_le_self
        have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ T := by
          apply ae_iff.mpr
          simpa only [ne_eq,not_not,Set.setOf_eq_eq_singleton] using
            (measure_singleton (μ := (volume : Measure ℝ)) T)
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
          hne.filter_mono (ae_mono hle)] with r hr hne
        exact lt_of_le_of_ne (hr.2.trans ht.2) hne
      have hLT : ∀ᵐ w : Ω × ℝ ∂ν, w.2 < T := Measure.quasiMeasurePreserving_snd.ae hlt
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hτ,hLT] with w htw hw
      have hconv := continuous_subtype_val.continuousAt.tendsto.comp htw
      have hs' : ∀ᶠ n in atTop, w.2 ≤ (τ n w.1).val :=
        (hconv.eventually (Ioi_mem_nhds hw)).mono (fun _ h => le_of_lt h)
      exact tendsto_const_nhds.congr' (hs'.mono (fun n hn => by simp [E,hn]))
  have hlim := tendsto_nhds_unique (he.sub (tendsto_const_nhds (x := ∫ ξ, φ (Z ξ t₀) ∂μ)))
    (hl.congr' (Eventually.of_forall (fun n => (hStop φ hφ hk s n).symm)))
  have hmap (r : ℝ) (f : ℝ → ℝ) (hf : StronglyMeasurable f) :
      (∫ x, f x ∂(scalarProcessMarginal μ hT hZm r : Measure ℝ)) =
        ∫ ξ, f (Z ξ (scalarTimeClamp T hT r)) ∂μ := by
    rw [scalarProcessMarginal_toMeasure]
    exact integral_map_of_stronglyMeasurable ((ContinuousMap.measurable_eval _).comp hZm) hf
  have hs : scalarTimeClamp T hT t = s := Subtype.ext (scalarTimeClamp_value T hT t ht)
  have hzero : scalarTimeClamp T hT 0 = t₀ := Subtype.ext (scalarTimeClamp_value T hT 0 ⟨le_rfl,hT⟩)
  change (∫ x, φ x ∂(scalarProcessMarginal μ hT hZm t : Measure ℝ)) =
    (∫ x, φ x ∂(scalarProcessMarginal μ hT hZm 0 : Measure ℝ)) +
      ∫ r in 0..t,∫ x, (σ (r,x)^2/2*deriv (deriv φ) x+b (r,x)*deriv φ x)
        ∂(scalarProcessMarginal μ hT hZm r : Measure ℝ)
  have hEnd' : (∫ ξ, φ (Z ξ s) ∂μ) = (∫ ξ, φ (Z ξ t₀) ∂μ) + ∫ w, G φ w ∂ν := by
    linarith only [hlim]
  rw [hmap t φ hφ.continuous.stronglyMeasurable,hmap 0 φ hφ.continuous.stronglyMeasurable,
    hs,hzero,hEnd',intervalIntegral.integral_of_le ht.1,integral_prod_symm (G φ) hi]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro r
  have heq (x : ℝ) : σ (r,x)^2/2*deriv (deriv φ) x+b (r,x)*deriv φ x = F (r,x) := by
    dsimp [F]
    ring
  simp_rw [heq]
  exact (hmap r (fun x => F (r,x)) (hF.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable).symm

/-- The expected common-stop identities imply equality of the paths
for a bounded elliptic equation. The initial law may be arbitrary. -/
theorem scalar_paths_ae_eq_of_stopped_maximum_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T amin amax B : ℝ} (hT : 0 < T) (hmin : 0 < amin)
    (σ b : ℝ × ℝ → ℝ) (hσ : Measurable σ) (hb : Measurable b)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, (σ (t,x))^2 ∈ Icc amin amax ∧ |b (t,x)| ≤ B)
    (X Y : Ω → C(Icc (0 : ℝ) T,ℝ)) (hX : Measurable X) (hY : Measurable Y)
    (hzero : ∀ᵐ ξ ∂μ, X ξ ⟨0,le_rfl,hT.le⟩ = Y ξ ⟨0,le_rfl,hT.le⟩)
    (heqX : HasScalarWeakEquationWithDrift (scalarProcessMarginal μ hT.le hX) (fun z => (σ z)^2) b T)
    (heqY : HasScalarWeakEquationWithDrift (scalarProcessMarginal μ hT.le hY) (fun z => (σ z)^2) b T)
    (τ : ℕ → Ω → Icc (0 : ℝ) T) (hτm : ∀ n, Measurable (τ n))
    (hτ : ∀ᵐ ξ ∂μ, Tendsto (fun n => τ n ξ) atTop (𝓝 (⟨T,hT.le,le_rfl⟩ : Icc (0 : ℝ) T))) :
    let Z := scalarMaximumPath X Y
    let G := fun (φ : ℝ → ℝ) (w : Ω × ℝ) =>
      let x := Z w.1 (scalarTimeClamp T hT.le w.2)
      b (w.2,x)*deriv φ x+σ (w.2,x)^2*deriv (deriv φ) x/2
    (∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t : Icc (0 : ℝ) T, ∀ n : ℕ,
      (∫ ξ, φ (Z ξ (min t (τ n ξ))) ∂μ) -
        (∫ ξ, φ (Z ξ ⟨0,le_rfl,hT.le⟩) ∂μ) =
      ∫ w : Ω × ℝ, (if w.2 ≤ (τ n w.1).val then G φ w else 0)
        ∂μ.prod (volume.restrict (Ioc 0 t.val))) →
    X =ᵐ[μ] Y := by
  intro Z G hStop
  have hB (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : |σ (t,x)| ≤ Real.sqrt amax ∧ |b (t,x)| ≤ B := by
    have hh := hAB t ht x
    exact ⟨by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hh.1.2,hh.2⟩
  have hMax := scalar_maximum_weak_equation_of_stopped_tests μ hT.le X Y hX hY
    σ b hσ hb (Real.sqrt amax) B hB τ hτm hτ hStop
  exact scalar_paths_ae_eq_of_maximum_forward_equation μ hT hmin (fun z => (σ z)^2) b
    (hσ.pow_const 2) hb hAB X Y hX hY hzero heqX heqY hMax

end LSV
