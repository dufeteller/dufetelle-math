/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyRectangleFiniteEntropy

/-! Transfer between Bochner L² curves and their joint real space-time
representatives for the finite Fourier approximations. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace LSV

/-- Fubini transfers L² and the exact norm from real L² sections to
a measurable joint representative. -/
theorem memLp_two_of_real_sections {S Z : Type*} [MeasurableSpace S] [MeasurableSpace Z]
    {μ : Measure S} {ν : Measure Z} [SFinite μ] [SFinite ν]
    (f : S × Z → ℝ) (W : S → Lp ℝ 2 ν)
    (mf : AEStronglyMeasurable f (μ.prod ν)) (hW : MemLp W 2 μ)
    (he : ∀ᵐ t ∂μ, (W t : Z → ℝ)=ᵐ[ν] fun z => f (t,z)) :
    ∃ hf : MemLp f 2 (μ.prod ν), ‖hf.toLp f‖^2=‖hW.toLp W‖^2 := by
  have H (U : Lp ℝ 2 ν) : ‖U‖^2=∫ z, (U z)^2 ∂ν := by
    simpa only [Lp.toLp_coeFn] using real_L2_norm_sq (Lp.memLp U)
  have e : ∀ᵐ t ∂μ, (∫ z, f (t,z)^2 ∂ν)=‖W t‖^2 := by
    filter_upwards [he] with t ht
    rw [H]
    exact integral_congr_ae (ht.mono (fun _ hz => congrArg (·^2) hz.symm))
  have hi : Integrable (fun w : S × Z => f w^2) (μ.prod ν) := by
    apply (integrable_prod_iff (mf.pow 2)).2
    refine ⟨?_,?_⟩
    · filter_upwards [he] with t ht
      exact (Lp.memLp (W t)).integrable_sq.congr
        (ht.mono (fun _ h => congrArg (·^2) h))
    · refine (hW.integrable_norm_pow (by decide : (2:ℕ)≠0)).congr ?_
      filter_upwards [e] with t ht
      change ‖W t‖^2=∫ z, ‖f (t,z)^2‖ ∂ν
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using ht.symm
  have hf := (memLp_two_iff_integrable_sq mf).2 hi
  refine ⟨hf,?_⟩
  rw [real_L2_norm_sq hf,integral_prod _ hi,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e,hW.coeFn_toLp] with t ht hrep
  change _=⟪(hW.toLp W) t,(hW.toLp W) t⟫_ℝ
  rw [hrep,real_inner_self_eq_norm_sq,ht]

/-- Joint L² convergence follows from the convergence in Bochner L²
of sections representing the same functions. -/
theorem tendsto_L2_of_real_sections {S Z : Type*} [MeasurableSpace S] [MeasurableSpace Z]
    {μ : Measure S} {ν : Measure Z} [SFinite μ] [SFinite ν]
    (f : ℕ → S × Z → ℝ) (F : S × Z → ℝ)
    (W : ℕ → Lp (Lp ℝ 2 ν) 2 μ) (U : Lp (Lp ℝ 2 ν) 2 μ)
    (mf : ∀ n, AEStronglyMeasurable (f n) (μ.prod ν)) (mF : AEStronglyMeasurable F (μ.prod ν))
    (hf : ∀ n, ∀ᵐ t ∂μ, (W n t : Z → ℝ)=ᵐ[ν] fun z => f n (t,z))
    (hF : ∀ᵐ t ∂μ, (U t : Z → ℝ)=ᵐ[ν] fun z => F (t,z))
    (hW : Tendsto W atTop (𝓝 U)) :
    ∃ ifn : ∀ n, MemLp (f n) 2 (μ.prod ν), ∃ iF : MemLp F 2 (μ.prod ν),
      Tendsto (fun n => (ifn n).toLp (f n)) atTop (𝓝 (iF.toLp F)) := by
  choose iFₙ _hi using fun n => memLp_two_of_real_sections (f n) (W n) (mf n) (Lp.memLp (W n)) (hf n)
  obtain ⟨iF,_⟩ := memLp_two_of_real_sections F U mF (Lp.memLp U) hF
  refine ⟨iFₙ,iF,?_⟩
  have he (n : ℕ) :
      ‖(iFₙ n).toLp (f n)-iF.toLp F‖ = ‖W n-U‖ := by
    have hw : ∀ᵐ t ∂μ, ((W n-U) t : Z → ℝ) =ᵐ[ν] fun z => f n (t,z)-F (t,z) := by
      filter_upwards [Lp.coeFn_sub (W n) U,hf n,hF] with t ht ha hb
      change (W n-U) t=W n t-U t at ht
      rw [ht]
      filter_upwards [Lp.coeFn_sub (W n t) (U t),ha,hb] with z hz hz' hz''
      change (W n t-U t) z=W n t z-U t z at hz
      rw [hz,hz',hz'']
    obtain ⟨iD,eD⟩ := memLp_two_of_real_sections (fun w => f n w-F w) (W n-U)
      ((mf n).sub mF) (Lp.memLp _) hw
    have eS : iD.toLp (fun w => f n w-F w)=(iFₙ n).toLp (f n)-iF.toLp F := by
      rw [← MemLp.toLp_sub]
      exact iD.toLp_congr _ (ae_of_all _ (fun _ => rfl))
    have eD' : ‖(iFₙ n).toLp (f n)-iF.toLp F‖^2 = ‖W n-U‖^2 := by
      rw [← eS]
      simpa only [Lp.toLp_coeFn] using eD
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eD'
  have h := tendsto_iff_norm_sub_tendsto_zero.mp hW
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (h.congr' (Eventually.of_forall (fun n => (he n).symm)))

namespace CommonMarginal

/-- The same finite Fourier projections converge strongly on the
joint time-space cell, using its original real representative. -/
theorem tendsto_realRectangleProjection_joint {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (s : ℕ → Finset (Fin 2 → ℤ)) (hs : Tendsto s atTop atTop)
    (U : ℝ → RectangleState Lx Ly) (hU : MemLp U 2 (activeTimeMeasure T))
    (p : ℝ × (ℝ × ℝ) → ℝ)
    (mp : AEStronglyMeasurable p ((activeTimeMeasure T).prod ((cellMeasure Lx).prod (cellMeasure Ly))))
    (he : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ z ∂(cellMeasure Lx).prod (cellMeasure Ly),
      U t z=(p (t,z):ℂ)) :
    let μ := (activeTimeMeasure T).prod ((cellMeasure Lx).prod (cellMeasure Ly))
    let P := fun n (w : ℝ × (ℝ × ℝ)) => realRectangleProjection hx hy (s n) (U w.1) w.2
    ∃ hp : ∀ n, MemLp (P n) 2 μ, ∃ h₀ : MemLp p 2 μ,
      Tendsto (fun n => (hp n).toLp (P n)) atTop (𝓝 (h₀.toLp p)) := by
  intro μ P
  let τ := activeTimeMeasure T
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let A := Complex.reCLM.compLpL 2 ν
  let b := rectangleFourierBasis hx hy
  let U₀ := hU.toLp U
  let W := fun n => (A.compLpL 2 τ) ((hilbertPartialSum b (s n)).compLpL 2 τ U₀)
  let W₀ := (A.compLpL 2 τ) U₀
  haveI (L : ℝ) : IsFiniteMeasure (cellMeasure L) := ⟨by simp [cellMeasure,Measure.smul_apply]; finiteness⟩
  have mP (n : ℕ) : AEStronglyMeasurable (P n) μ := by
    let B := fun i : Fin 2 → ℤ => fun w : ℝ × (ℝ × ℝ) => ⟪b i,U w.1⟫_ℂ*character Lx Ly i w.2
    have mB (i) : AEStronglyMeasurable (B i) μ := by
      have m := (innerSL ℂ (b i)).continuous.comp_aestronglyMeasurable hU.aestronglyMeasurable
      exact m.comp_fst.mul ((character_test hx hy i).1.continuous.aestronglyMeasurable.comp_snd)
    exact Complex.continuous_re.comp_aestronglyMeasurable
      ((s n).aestronglyMeasurable_fun_sum (fun i _ => mB i))
  have er (n : ℕ) : ∀ᵐ t ∂τ, (W n t : ℝ × ℝ → ℝ)=ᵐ[ν] fun z => P n (t,z) := by
    filter_upwards [A.coeFn_compLpL ((hilbertPartialSum b (s n)).compLpL 2 τ U₀),
      (hilbertPartialSum b (s n)).coeFn_compLpL U₀,hU.coeFn_toLp] with t ht ht' ht''
    change W n t=A (((hilbertPartialSum b (s n)).compLpL 2 τ U₀) t) at ht
    rw [ht,ht',ht'']
    exact rectangle_real_projection_represents_polynomial hx hy (s n) (U t)
  have e₀ : ∀ᵐ t ∂τ, (W₀ t : ℝ × ℝ → ℝ)=ᵐ[ν] fun z => p (t,z) := by
    filter_upwards [A.coeFn_compLpL U₀,hU.coeFn_toLp,he] with t ht ht' ht''
    change W₀ t=A (U₀ t) at ht
    rw [ht,ht']
    filter_upwards [Complex.reCLM.coeFn_compLpL (U t),ht''] with z hz hz'
    change A (U t) z=(U t z).re at hz
    rw [hz,hz',Complex.ofReal_re]
  have hW : Tendsto W atTop (𝓝 W₀) :=
    ((A.compLpL 2 τ).continuous.tendsto _).comp (tendsto_L2_hilbertPartialSum b s hs U₀)
  exact tendsto_L2_of_real_sections _ _ W W₀ mP mp er e₀ hW

end CommonMarginal
end LSV
