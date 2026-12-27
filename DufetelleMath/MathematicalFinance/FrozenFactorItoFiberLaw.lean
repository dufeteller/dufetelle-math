/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.FrozenFactorItoProbabilityLimit
import Foundations.Probability.IndependentProductFactor
import LSV.LocalizedItoAlgebra
import LSV.LocalizedItoRepresentatives

/-! Fiber identification for conditional finite-energy Itô integrals. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV.OriginalLSVCoefficientValues

open DufetelleMath.Probability

/-- The actual finite-energy Itô integrals on the product of factor
and driver spaces agree, on almost every factor fiber, with the
continuous integrals of the frozen deterministic controls. No uniform
bound over factor samples is needed. -/
theorem exists_finiteEnergy_factor_Ito_frozen_gaussian_versions
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {A Ω E : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [Countable E]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (f : E → Icc (0 : ℝ) d.T → A → ℝ)
    (hfm : ∀ e, Measurable (Function.uncurry (f e)))
    (C : A → E → ℝ) (hC : ∀ a e, 0 ≤ C a e) (hB : ∀ a e t, |f e t a| ≤ C a e)
    (J : E → Icc (0 : ℝ) d.T → A × Ω → ℝ)
    (hJc : ∀ e, ∀ᵐ z ∂ν.prod μ, Continuous (J e · z))
    (hJ : ∀ e, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) (revealedFactorFiltration ℱ)
      (fun t (z : A × Ω) => W t z.2)
      (fun s z => f e (scalarTimeClamp d.T hT.le s) z.1) (J e)) :
    let I := Icc (0 : ℝ) d.T
    ∃ K : A → E → I → Ω → ℝ,
      (∀ a, IsGaussianProcess (fun i : E × I => K a i.1 i.2) μ ∧
        ∀ e, Martingale (K a e) ℱ μ ∧
          d.IsUniformGridItoIntegral hT.le μ ℱ W
            (fun s _ => f e (scalarTimeClamp d.T hT.le s) a) (K a e)) ∧
      ∀ᵐ a ∂ν, ∀ᵐ ω ∂μ, ∀ e t, J e t (a,ω) = K a e t ω := by
  intro I
  let 𝒢 : Filtration I (inferInstance : MeasurableSpace (A × Ω)) := revealedFactorFiltration ℱ
  let U := fun (e : E) (t : I) (z : A × Ω) => f e t z.1
  let Wp := fun (t : I) (z : A × Ω) => W t z.2
  let F := fun (e : E) => d.progressiveRealExtension hT.le (U e)
  let Uc := fun (n : ℕ) (e : E) (t : I) (z : A × Ω) => clip (n+1 : ℝ) (U e t z)
  let Fc := fun (n : ℕ) (e : E) => d.progressiveRealExtension hT.le (Uc n e)
  have hWp : Martingale Wp 𝒢 (ν.prod μ) := martingale_revealedFactorFiltration ν μ ℱ hW
  have hQp : Martingale (fun t z => (Wp t z)^2-t.val) 𝒢 (ν.prod μ) :=
    martingale_revealedFactorFiltration ν μ ℱ hQ
  have hW₂ (t : I) : MemLp (W t) 2 μ := (hWg.hasGaussianLaw_eval t).memLp_two
  have hW₂p (t : I) : MemLp (Wp t) 2 (ν.prod μ) :=
    (hW₂ t).comp_measurePreserving measurePreserving_snd
  have hfiber (a : A) (e : E) : Measurable (fun t => f e t a) :=
    (hfm e).comp (measurable_id.prodMk measurable_const)
  have hU (e : E) : IsStronglyProgressive 𝒢 (U e) := by
    intro t
    change StronglyMeasurable[((inferInstance : MeasurableSpace (Iic t)).prod
      ((inferInstance : MeasurableSpace A).prod (ℱ t)))]
      (fun z : Iic t × (A × Ω) => f e z.1.val z.2.1)
    exact ((hfm e).comp ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).stronglyMeasurable
  have hUc (n : ℕ) (e : E) : IsStronglyProgressive 𝒢 (Uc n e) :=
    fun t => (continuous_clip (n+1 : ℝ)).comp_stronglyMeasurable (hU e t)
  have hc (n : ℕ) : 0 ≤ (n+1 : ℝ) := by positivity
  have hUb (n : ℕ) (e : E) (t : I) (z : A × Ω) : |Uc n e t z| ≤ (n+1 : ℝ) :=
    clip_abs_le _ _ (hc n)
  have hClipped (n : ℕ) (e : E) :
      ∃ Jn : I → A × Ω → ℝ, Martingale Jn 𝒢 (ν.prod μ) ∧ (∀ᵐ z ∂ν.prod μ, Continuous (Jn · z)) ∧
        d.IsUniformGridItoIntegral hT.le (ν.prod μ) 𝒢 Wp (Fc n e) Jn := by
    obtain ⟨Jn,_,hJn⟩ := d.exists_uniformGridItoIntegral_of_progressive hT (ν.prod μ) 𝒢
      Wp hWp hQp hW₂p (Uc n e) (hUc n e) (n+1 : ℝ) (hc n) (hUb n e)
    exact hJn.exists_continuous_version (hT := hT) hWp hW₂p (fun z => hWc z.2)
  choose Jn hJnM hJnc hJn using hClipped
  have hJnf (n : ℕ) (e : E) := (hJn n e).toFiniteEnergy (hJnM n e).stronglyAdapted
  have hKclip (n : ℕ) := d.exists_bounded_factor_Ito_frozen_gaussian_versions hT ν μ ℱ 𝒢
    W hW hQ hWg hWc hWp hQp hW₂p
    (fun e t a => clip (n+1 : ℝ) (f e t a))
    (fun e a => (continuous_clip (n+1 : ℝ)).measurable.comp (hfiber a e))
    (hUc n) (fun _ => (n+1 : ℝ)) (fun _ => hc n)
    (fun e t a => clip_abs_le _ _ (hc n)) (Jn n) (hJnM n) (hJnc n) (hJn n)
  choose Kclip hKclipI hKclipEq using hKclip
  have hK (a : A) := d.exists_deterministic_Ito_gaussian_continuous_process hT μ ℱ W hW hQ hWg hWc
    (fun e t => f e t a) (hfiber a) (C a) (hC a) (hB a)
  choose K hKI hKg using hK
  have hClipEq (a : A) (e : E) (t : I) :
      ∀ᶠ n : ℕ in atTop, Kclip n a e t =ᵐ[μ] K a e t := by
    obtain ⟨N,hN⟩ := exists_nat_gt (C a e)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hF : (fun s (_ : Ω) => clip (n+1 : ℝ) (f e (scalarTimeClamp d.T hT.le s) a)) =
        fun s (_ : Ω) => f e (scalarTimeClamp d.T hT.le s) a := by
      funext s ω
      exact clip_eq _ _ ((hB a e _).trans (by linarith))
    have hKA := (hKclipI n a).2 e |>.2
    rw [hF] at hKA
    exact hKA.unique (hT := hT) (hKI a e).2.2 hW hQ hW₂ t
  have hConv (e : E) (t : I) : TendstoInMeasure (ν.prod μ) (fun n => Jn n e t) atTop (J e t) := by
    let timeFull := volume.restrict (Ioc 0 d.T)
    let timePrefix := volume.restrict (Ioc 0 t.val)
    have hF₂ := (hJ e).integrand_memLp
    have hFc₂ := fun n => (hJnf n e).integrand_memLp
    have hFull : Tendsto (fun n => ∫ z : (A × Ω) × ℝ,(Fc n e z.2 z.1-F e z.2 z.1)^2
        ∂(ν.prod μ).prod timeFull) atTop (𝓝 0) := clip_square_error_tendsto _ _ hF₂
    have hPrefix := timeLaw_square_error_prefix (ν.prod μ) d.T t.val t.2.2
      (fun n => Fc n e) (F e) hFc₂ hF₂ hFull
    have hEq (n : ℕ) : (∫ z,(Jn n e t z-J e t z)^2 ∂ν.prod μ) =
        ∫ z : (A × Ω) × ℝ,(Fc n e z.2 z.1-F e z.2 z.1)^2 ∂(ν.prod μ).prod timePrefix := by
      rw [(hJnf n e).difference_isometry (hT := hT) (hJ e) hWp hQp hW₂p]
      exact (integral_prod _
        ((timeLaw_memLp_prefix _ _ _ t.2.2 (Fc n e) (hFc₂ n)).sub
          (timeLaw_memLp_prefix _ _ _ t.2.2 (F e) hF₂)).integrable_sq).symm
    exact tendstoInMeasure_of_square_error (ν.prod μ) (fun n => Jn n e t) (J e t)
      (fun n => ((hJnf n e).integral_memLp t).sub ((hJ e).integral_memLp t)) _ hPrefix (fun n => (hEq n).le)
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense I
  let : Countable D := hDc.to_subtype
  have hEq (i : E × D) : ∀ᵐ a ∂ν, (fun ω => J i.1 i.2.val (a,ω)) =ᵐ[μ] K a i.1 i.2.val := by
    obtain ⟨s,hs,hAe⟩ := (hConv i.1 i.2.val).exists_seq_tendsto_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hAe,ae_all_iff.mpr hKclipEq] with a ha hka
    have hAlla : ∀ᵐ ω ∂μ, ∀ n, Jn n i.1 i.2.val (a,ω) = Kclip n a i.1 i.2.val ω :=
      ae_all_iff.mpr (fun n => (hka n).mono (fun ω hω => hω i.1 i.2.val))
    have hEvent := (hs.tendsto_atTop.eventually (hClipEq a i.1 i.2.val))
    obtain ⟨N,hN⟩ := eventually_atTop.1 hEvent
    have hConst : ∀ᵐ ω ∂μ, ∀ n : ℕ, N ≤ n → Kclip (s n) a i.1 i.2.val ω = K a i.1 i.2.val ω := by
      apply ae_all_iff.mpr
      intro n
      by_cases hn : N ≤ n
      · exact (hN n hn).mono (fun _ he _ => he)
      · exact ae_of_all _ (fun _ h => (hn h).elim)
    filter_upwards [ha,hAlla,hConst] with ω hω hAω hCω
    have hlim : Tendsto (fun n => Jn (s n) i.1 i.2.val (a,ω)) atTop (𝓝 (K a i.1 i.2.val ω)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      exact ((hAω (s n)).trans (hCω n hn)).symm
    exact tendsto_nhds_unique hω hlim
  have hJcf : ∀ᵐ a ∂ν, ∀ᵐ ω ∂μ, ∀ e, Continuous (J e · (a,ω)) :=
    Measure.ae_ae_of_ae_prod (ae_all_iff.mpr hJc)
  refine ⟨K,fun a => ⟨hKg a, fun e => ⟨(hKI a e).1,(hKI a e).2.2⟩⟩,?_⟩
  filter_upwards [ae_all_iff.mpr hEq,hJcf] with a ha hcJ
  have hcK : ∀ᵐ ω ∂μ, ∀ e, Continuous (K a e · ω) := ae_all_iff.mpr (fun e => (hKI a e).2.1)
  filter_upwards [ae_all_iff.mpr ha,hcJ,hcK] with ω hω hJω hKω
  intro e t
  exact (show EqOn (fun s => J e s (a,ω)) (fun s => K a e s ω) D from
    fun s hs => hω (e,⟨s,hs⟩)).closure (hJω e) (hKω e) (hDd t)

end LSV.OriginalLSVCoefficientValues
