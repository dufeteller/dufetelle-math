/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PlanarCompactTestLocalization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Removing the planar generator localization under path domination. -/

open LSV MeasureTheory ProbabilityTheory Filter Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- An integrable pathwise bound removes the spatial exits from the
expectation identity. The measure is the original canonical law
throughout the limit. -/
theorem planar_generator_expectation_zero_of_domination
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) (c : PlanarCoefficientField)
    (P : ProbabilityMeasure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
    (hi : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (c.generator ψ) ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)))
    (hM : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Martingale (c.pathGeneratorCompensated ψ d.T hT.le) (planarNaturalPathFiltration d.T)
        (P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)))
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (D : C(Icc (0 : ℝ) d.T, ℝ × ℝ) → ℝ)
    (hD : Integrable D (P : Measure _))
    (hBound : ∀ᵐ u ∂(P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)),
      ∀ t : Icc (0 : ℝ) d.T, ‖c.pathGeneratorCompensated φ d.T hT.le t u‖ ≤ D u)
    (t : Icc (0 : ℝ) d.T) :
    Integrable (c.pathGeneratorCompensated φ d.T hT.le t) (P : Measure _) ∧
      (∫ u, c.pathGeneratorCompensated φ d.T hT.le t u ∂(P : Measure _)) = 0 := by
  let _ : Fact ((0 : ℝ) ≤ d.T) := ⟨hT.le⟩
  let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := P
  let t₀ : Icc (0 : ℝ) d.T := ⟨0, le_rfl, hT.le⟩
  let F := c.pathGeneratorCompensated φ d.T hT.le
  let stopped := fun (n : ℕ) s u => F (min s (planarPathExit d.T hT.le ((n : ℝ)+1) u)) u
  have hStopped (n : ℕ) : Martingale (stopped n)
      (relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)) μ :=
    by simpa only [Nat.cast_add,Nat.cast_one] using
      d.planar_smooth_generator_stopped_martingale_of_compact_tests hT c P hi hM φ hφ (n+1)
  have hInitial (n : ℕ) (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) : stopped n t₀ u = 0 := by
    dsimp only [stopped]
    rw [min_eq_left (show t₀ ≤ planarPathExit d.T hT.le ((n : ℝ)+1) u from
      (planarPathExit d.T hT.le ((n : ℝ)+1) u).2.1)]
    exact c.pathGeneratorCompensated_zero φ d.T hT.le u
  have hZero (n : ℕ) : (∫ u, stopped n t u ∂μ) = 0 := by
    have h := (hStopped n).setIntegral_eq (show t₀ ≤ t from t.2.1) MeasurableSet.univ
    simpa only [setIntegral_univ,hInitial,integral_zero] using h.symm
  have hLim : ∀ᵐ u ∂μ, Tendsto (fun n => stopped n t u) atTop (𝓝 (F t u)) := by
    apply ae_of_all
    intro u
    obtain ⟨k,hk⟩ := energyLevelStop_exhausts
      (fun s (v : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) => ‖planarStoppedPath s v‖)
      planarStoppedPath_norm_monotone u
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    have hEnd : planarPathExit d.T hT.le ((n : ℝ)+1) u = ⊤ := hk n hn
    rw [show stopped n t u = F (min t (planarPathExit d.T hT.le ((n : ℝ)+1) u)) u from rfl,
      hEnd,min_eq_left le_top]
  have hMeas (n : ℕ) : AEStronglyMeasurable (stopped n t) μ :=
    ((hStopped n).integrable t).aestronglyMeasurable
  have hDom (n : ℕ) : ∀ᵐ u ∂μ, ‖stopped n t u‖ ≤ D u :=
    hBound.mono (fun u h => h (min t (planarPathExit d.T hT.le ((n : ℝ)+1) u)))
  have hInt : Integrable (F t) μ := hD.mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hMeas hLim) (hBound.mono (fun _ h => h t))
  refine ⟨hInt,?_⟩
  have hTendsto := tendsto_integral_of_dominated_convergence D hMeas hD hDom hLim
  simp only [hZero] at hTendsto
  exact (tendsto_nhds_unique tendsto_const_nhds hTendsto).symm

/-- Weak moment evolution on the canonical path law. An integrable
bound on the test and its generator along the path both removes the
stops and justifies time integration of the marginal expectations. -/
theorem planar_generator_integral_evolution_of_domination
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) (c : PlanarCoefficientField)
    (P : ProbabilityMeasure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
    (hi : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (c.generator ψ) ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)))
    (hM : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Martingale (c.pathGeneratorCompensated ψ d.T hT.le) (planarNaturalPathFiltration d.T)
        (P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)))
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (D : C(Icc (0 : ℝ) d.T, ℝ × ℝ) → ℝ)
    (hD : Integrable D (P : Measure _))
    (hTest : ∀ᵐ u ∂(P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)),
      ∀ t : Icc (0 : ℝ) d.T, ‖φ (u t)‖ ≤ D u)
    (hGenerator : ∀ᵐ u ∂(P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)),
      ∀ s ∈ Ioc (0 : ℝ) d.T, ‖c.generator φ (s,u (scalarTimeClamp d.T hT.le s))‖ ≤ D u)
    (t : Icc (0 : ℝ) d.T) :
    (∫ u : C(Icc (0 : ℝ) d.T, ℝ × ℝ), φ (u t) ∂(P : Measure _)) =
      (∫ u : C(Icc (0 : ℝ) d.T, ℝ × ℝ), φ (u ⟨0,le_rfl,hT.le⟩) ∂(P : Measure _)) +
        ∫ s in Ioc (0 : ℝ) (t : ℝ),
          ∫ u : C(Icc (0 : ℝ) d.T, ℝ × ℝ), c.generator φ (s,u (scalarTimeClamp d.T hT.le s)) ∂(P : Measure _) := by
  let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := P
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let F := fun (s : ℝ) (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) =>
    c.generator φ (s,u (scalarTimeClamp d.T hT.le s))
  let ν := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let _ : IsFiniteMeasure ν := by
    constructor
    simp [ν,Real.volume_Ioc]
  have hGenMeas : Measurable (fun w : C(Icc (0 : ℝ) d.T, ℝ × ℝ) × ℝ => F w.2 w.1) := by
    apply (c.generator_measurable φ hφ).comp (measurable_snd.prodMk ?_)
    fun_prop
  have hGenInt : Integrable (fun w : C(Icc (0 : ℝ) d.T, ℝ × ℝ) × ℝ => F w.2 w.1) (μ.prod ν) := by
    let Dm := hD.aestronglyMeasurable.mk D
    have hDmEq : D =ᵐ[μ] Dm := hD.aestronglyMeasurable.ae_eq_mk
    have hDm : Measurable Dm := hD.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    apply ((hD.congr hDmEq).comp_fst (ν := ν)).mono' hGenMeas.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hGenMeas.norm (hDm.comp measurable_fst))).mpr
    filter_upwards [hGenerator,hDmEq] with u hu he
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ (fun s hs => by
        change ‖F s u‖ ≤ Dm u
        rw [← he]
        exact hu s ⟨hs.1,hs.2.trans t.2.2⟩))
  have hDom : ∀ᵐ u ∂μ, ∀ s : Icc (0 : ℝ) d.T,
      ‖c.pathGeneratorCompensated φ d.T hT.le s u‖ ≤ (2+d.T)*D u := by
    filter_upwards [hTest,hGenerator] with u hu hg
    intro s
    have hD₀ : 0 ≤ D u := (norm_nonneg _).trans (hu s)
    have hAlong : ‖planarPathCoefficientIntegral (c.generator φ) d.T hT.le (s : ℝ) u‖ ≤
        (s : ℝ)*D u := by
      have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc 0 (s : ℝ)))
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (ae_of_all _ (fun r hr => hg r ⟨hr.1,hr.2.trans s.2.2⟩)))
      simpa only [planarPathCoefficientIntegral,Measure.real,Measure.restrict_apply_univ,
        Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal s.2.1,mul_comm] using h
    calc
      _ ≤ ‖φ (u s)‖+‖φ (u t₀)‖+
        ‖planarPathCoefficientIntegral (c.generator φ) d.T hT.le (s : ℝ) u‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ D u + D u + d.T*D u :=
        add_le_add (add_le_add (hu s) (hu t₀)) (hAlong.trans (mul_le_mul_of_nonneg_right s.2.2 hD₀))
      _ = _ := by ring
  obtain ⟨_, hZero⟩ := planar_generator_expectation_zero_of_domination d hT c P hi hM φ hφ _
    (hD.const_mul (2+d.T)) hDom t
  have hAt (s : Icc (0 : ℝ) d.T) : Integrable (fun u : C(Icc (0 : ℝ) d.T, ℝ × ℝ) => φ (u s)) μ :=
    hD.mono' (hφ.continuous.measurable.comp (ContinuousMap.measurable_eval s)).aestronglyMeasurable
      (hTest.mono (fun u hu => hu s))
  have hFubini : (∫ u, (∫ s, F s u ∂ν) ∂μ) = ∫ s, (∫ u, F s u ∂μ) ∂ν :=
    (integral_prod _ hGenInt).symm.trans (integral_prod_symm _ hGenInt)
  change (∫ u, (φ (u t)-φ (u t₀)) - (∫ s, F s u ∂ν) ∂μ) = 0 at hZero
  have hFint : Integrable (fun u => ∫ s, F s u ∂ν) μ := hGenInt.integral_prod_left
  have hSubtract :
      (∫ u, (φ (u t)-φ (u t₀)) - (∫ s, F s u ∂ν) ∂μ) =
        ((∫ u, φ (u t) ∂μ)-(∫ u, φ (u t₀) ∂μ)) - (∫ u, (∫ s, F s u ∂ν) ∂μ) := by
    have hInt : Integrable (fun u => φ (u t)-φ (u t₀)) μ := (hAt t).sub (hAt t₀)
    exact (integral_sub hInt hFint).trans
      (congrArg (fun a => a - (∫ u, ∫ s, F s u ∂ν ∂μ)) (integral_sub (hAt t) (hAt t₀)))
  rw [hSubtract,hFubini] at hZero
  linarith only [hZero]

end DufetelleMath.MathematicalFinance
