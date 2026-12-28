/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicDualRepresentation
import DufetelleMath.MathematicalFinance.PeriodicSobolevFourierTests
import Foundations.Analysis.DampedFourierDiffusion

/-! Periodic damped diffusion with constant drift and an H⁻¹ source. -/

open MeasureTheory Set LSV LSV.CommonMarginal intervalIntegral
open scoped InnerProductSpace ComplexConjugate

namespace DufetelleMath.MathematicalFinance

set_option maxHeartbeats 4000000 in
private theorem exists_periodic_damped_heat_fields {Lx Ly T : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T)
    (κ β : ℝ) (hκ : 0 < κ)
    (f : ℝ → periodicSobolevHminusOne Lx Ly) (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    let ν := (cellMeasure Lx).prod (cellMeasure Ly)
    let E := PeriodicRectangleL2 Lx Ly
    let C := Complex.ofRealCLM.compLpL 2 ν
    let R := Complex.reCLM.compLpL 2 ν
    let b := rectangleFourierBasis hx hy
    let c (n : Fin 2 → ℤ) := ((2 * Real.pi * (n 0 : ℝ) / Lx : ℝ) : ℂ) * Complex.I
    let d (n : Fin 2 → ℤ) := ((2 * Real.pi * (n 1 : ℝ) / Ly : ℝ) : ℂ) * Complex.I
    ∃ (B : periodicSobolevHminusOne Lx Ly →L[ℝ] (E × E × E))
      (U X Y : ℝ → RectangleState Lx Ly) (G : ℝ → periodicSobolevH1 Lx Ly),
      (∀ (g : periodicSobolevHminusOne Lx Ly) (v : periodicSobolevH1 Lx Ly),
        g v = ⟪(B g).1,v.val.1⟫_ℝ + ⟪(B g).2.1,v.val.2.1⟫_ℝ + ⟪(B g).2.2,v.val.2.2⟫_ℝ) ∧
      ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧ MemLp U 2 μ ∧ MemLp X 2 μ ∧
      MemLp Y 2 μ ∧ MemLp G 2 μ ∧
      (∀ᵐ s ∂μ, (G s).val = (R (U s),R (X s),R (Y s))) ∧
      ∀ t ∈ Icc 0 T, ∀ w x y : RectangleState Lx Ly,
        (∀ i, ⟪b i,x⟫_ℂ = c i * ⟪b i,w⟫_ℂ) →
        (∀ i, ⟪b i,y⟫_ℂ = d i * ⟪b i,w⟫_ℂ) →
        ⟪w,U t⟫_ℂ = ∫ s in 0..t, ⟪w,C ((B (f s)).1) - U s⟫_ℂ -
          ⟪x,κ • X s + β • U s - C ((B (f s)).2.1)⟫_ℂ -
          ⟪y,κ • Y s - C ((B (f s)).2.2)⟫_ℂ := by
  intro μ ν E C R b c d
  obtain ⟨B,hB⟩ := exists_periodicSobolevHminusOne_representation Lx Ly
  let V := periodicSobolevHminusOne Lx Ly
  let _ : NormedAddCommGroup V :=
    inferInstanceAs (NormedAddCommGroup (periodicSobolevH1 Lx Ly →L[ℝ] ℝ))
  let _ : NormedSpace ℝ V :=
    inferInstanceAs (NormedSpace ℝ (periodicSobolevH1 Lx Ly →L[ℝ] ℝ))
  let L₀ : V →L[ℝ] RectangleState Lx Ly :=
    C.comp ((ContinuousLinearMap.fst ℝ E (E × E)).comp B)
  let tail : V →L[ℝ] E × E := (ContinuousLinearMap.snd ℝ E (E × E)).comp B
  let L₁ : V →L[ℝ] RectangleState Lx Ly := C.comp ((ContinuousLinearMap.fst ℝ E E).comp tail)
  let L₂ : V →L[ℝ] RectangleState Lx Ly := C.comp ((ContinuousLinearMap.snd ℝ E E).comp tail)
  have i₀ : MemLp (L₀ ∘ f) 2 μ := L₀.comp_memLp' hf
  have i₁ : MemLp ((-L₁) ∘ f) 2 μ := (-L₁).comp_memLp' hf
  have i₂ : MemLp ((-L₂) ∘ f) 2 μ := (-L₂).comp_memLp' hf
  have hc (i : Fin 2 → ℤ) : conj (c i) = -c i := by
    dsimp only [c]
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hd (i : Fin 2 → ℤ) : conj (d i) = -d i := by
    dsimp only [d]
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  obtain ⟨U,X,Y,cU,hzero,hU,hX,hY,hgrad,hweak⟩ :=
    Analysis.exists_damped_fourier_advection_diffusion b hT (L₀ ∘ f) ((-L₁) ∘ f)
      ((-L₂) ∘ f) c d κ β hκ hc hd i₀ i₁ i₂
  obtain ⟨G,hG,eG⟩ := exists_memLp_periodicSobolevH1_of_fourier μ hx hy U X Y hU hX hY hgrad
  refine ⟨B,U,X,Y,G,hB,cU,hzero,hU,hX,hY,hG,eG,?_⟩
  intro t ht w x y hwx hwy
  rw [hweak t ht w x y hwx hwy]
  apply intervalIntegral.integral_congr
  intro s _
  change ⟪w,C ((B (f s)).1) - U s⟫_ℂ -
      ⟪x,-C ((B (f s)).2.1) + κ • X s + β • U s⟫_ℂ -
      ⟪y,-C ((B (f s)).2.2) + κ • Y s⟫_ℂ = _
  have e : -C ((B (f s)).2.1) + κ • X s + β • U s = κ • X s + β • U s - C ((B (f s)).2.1) := by
    abel
  rw [e, neg_add_eq_sub]

set_option maxHeartbeats 4000000 in
/-- A periodic Bochner H⁻¹ source gives a zero-trace Fourier heat solution
with damping. Its real part belongs to Bochner H¹. The integrated equation
holds against every complex test triple satisfying the spectral gradient identities. -/
theorem exists_periodic_damped_heat_of_dual {Lx Ly T : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T)
    (f : ℝ → periodicSobolevHminusOne Lx Ly) (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    let ν := (cellMeasure Lx).prod (cellMeasure Ly)
    let E := PeriodicRectangleL2 Lx Ly
    let C := Complex.ofRealCLM.compLpL 2 ν
    let R := Complex.reCLM.compLpL 2 ν
    let b := rectangleFourierBasis hx hy
    let c (n : Fin 2 → ℤ) := ((2 * Real.pi * (n 0 : ℝ) / Lx : ℝ) : ℂ) * Complex.I
    let d (n : Fin 2 → ℤ) := ((2 * Real.pi * (n 1 : ℝ) / Ly : ℝ) : ℂ) * Complex.I
    ∃ (B : periodicSobolevHminusOne Lx Ly →L[ℝ] (E × E × E))
      (U X Y : ℝ → RectangleState Lx Ly) (G : ℝ → periodicSobolevH1 Lx Ly),
      (∀ (g : periodicSobolevHminusOne Lx Ly) (v : periodicSobolevH1 Lx Ly),
        g v = ⟪(B g).1,v.val.1⟫_ℝ + ⟪(B g).2.1,v.val.2.1⟫_ℝ + ⟪(B g).2.2,v.val.2.2⟫_ℝ) ∧
      ContinuousOn U (Icc 0 T) ∧ U 0 = 0 ∧ MemLp G 2 μ ∧
      (∀ᵐ s ∂μ, (G s).val = (R (U s),R (X s),R (Y s))) ∧
      ∀ t ∈ Icc 0 T, ∀ w x y : RectangleState Lx Ly,
        (∀ i, ⟪b i,x⟫_ℂ = c i * ⟪b i,w⟫_ℂ) →
        (∀ i, ⟪b i,y⟫_ℂ = d i * ⟪b i,w⟫_ℂ) →
        ⟪w,U t⟫_ℂ = ∫ s in 0..t, ⟪w,C ((B (f s)).1) - U s⟫_ℂ -
          ⟪x,X s - C ((B (f s)).2.1)⟫_ℂ - ⟪y,Y s - C ((B (f s)).2.2)⟫_ℂ := by
  intro μ ν E C R b c d
  obtain ⟨B,U,X,Y,G,hB,cU,hzero,_,_,_,hG,eG,hweak⟩ :=
    exists_periodic_damped_heat_fields hx hy hT 1 0 zero_lt_one f hf
  exact ⟨B,U,X,Y,G,hB,cU,hzero,hG,eG, by simpa only [one_smul, zero_smul, add_zero] using hweak⟩

/-- The real part of the complex L² pairing against a real test is the
real L² pairing against the real part of the second input. -/
private theorem re_inner_complexify_Lp {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (v : Lp ℝ 2 ν) (z : Lp ℂ 2 ν) :
    let C := Complex.ofRealCLM.compLpL 2 ν
    let R := Complex.reCLM.compLpL 2 ν
    (⟪C v,z⟫_ℂ).re = ⟪v,R z⟫_ℝ := by
  intro C R
  rw [L2.inner_def,L2.inner_def]
  change Complex.re (∫ s, ⟪(C v) s,z s⟫_ℂ ∂ν) = ∫ s, ⟪v s,(R z) s⟫_ℝ ∂ν
  calc
    _ = ∫ s, (⟪(C v) s,z s⟫_ℂ).re ∂ν :=
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner (C v) z)).symm
    _ = _ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL v,Complex.reCLM.coeFn_compLpL z] with s hC hR
      change (C v) s = (v s : ℂ) at hC
      change (R z) s = (z s).re at hR
      rw [hC,hR,RCLike.inner_apply',Real.inner_apply]
      simp

private theorem re_compLpL_ofReal {S : Type*} [MeasurableSpace S] (ν : Measure S) (v : Lp ℝ 2 ν) :
    Complex.reCLM.compLpL 2 ν (Complex.ofRealCLM.compLpL 2 ν v) = v := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL v,
    Complex.reCLM.coeFn_compLpL (Complex.ofRealCLM.compLpL 2 ν v)] with s hC hR
  rw [hR,hC]
  rfl

/-- The unit-coefficient heat form on the periodic Sobolev space, including
its zero-order damping. This is a bounded map from H¹ to H⁻¹. -/
noncomputable def periodicDampedHeatForm (Lx Ly : ℝ) :
    periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly :=
  let E := PeriodicRectangleL2 Lx Ly
  let H := periodicSobolevH1 Lx Ly
  let tail := (ContinuousLinearMap.snd ℝ E (E × E)).comp H.subtypeL
  let p := (ContinuousLinearMap.fst ℝ E (E × E)).comp H.subtypeL
  let x := (ContinuousLinearMap.fst ℝ E E).comp tail
  let y := (ContinuousLinearMap.snd ℝ E E).comp tail
  let P (a : H →L[ℝ] E) := ((ContinuousLinearMap.compL ℝ H E ℝ).flip a).comp ((innerSL ℝ).comp a)
  P p + P x + P y

/-- The damped heat form pairs the values and the two Sobolev derivatives. -/
theorem periodicDampedHeatForm_apply {Lx Ly : ℝ} (g v : periodicSobolevH1 Lx Ly) :
    periodicDampedHeatForm Lx Ly g v =
      ⟪g.val.1,v.val.1⟫_ℝ + ⟪g.val.2.1,v.val.2.1⟫_ℝ + ⟪g.val.2.2,v.val.2.2⟫_ℝ := rfl

/-- The periodic weak form of the operator `α - κ Δ - β ∂ₓ`, defined on
real H¹ with values in its continuous dual. -/
noncomputable def periodicConstantDiffusionForm (Lx Ly κ β α : ℝ) :
    periodicSobolevH1 Lx Ly →L[ℝ] periodicSobolevHminusOne Lx Ly :=
  let E := PeriodicRectangleL2 Lx Ly
  let H := periodicSobolevH1 Lx Ly
  let tail := (ContinuousLinearMap.snd ℝ E (E × E)).comp H.subtypeL
  let p := (ContinuousLinearMap.fst ℝ E (E × E)).comp H.subtypeL
  let x := (ContinuousLinearMap.fst ℝ E E).comp tail
  let y := (ContinuousLinearMap.snd ℝ E E).comp tail
  let P (a b : H →L[ℝ] E) := ((ContinuousLinearMap.compL ℝ H E ℝ).flip b).comp ((innerSL ℝ).comp a)
  α • P p p + κ • (P x x + P y y) + β • P p x

/-- The value, gradient and drift pairings in the constant-coefficient form. -/
theorem periodicConstantDiffusionForm_apply {Lx Ly κ β α : ℝ} (g v : periodicSobolevH1 Lx Ly) :
    periodicConstantDiffusionForm Lx Ly κ β α g v =
      α * ⟪g.val.1,v.val.1⟫_ℝ + κ * (⟪g.val.2.1,v.val.2.1⟫_ℝ + ⟪g.val.2.2,v.val.2.2⟫_ℝ) +
        β * ⟪g.val.1,v.val.2.1⟫_ℝ := rfl

private theorem periodicConstantDiffusionForm_unit_damped (Lx Ly : ℝ) :
    periodicConstantDiffusionForm Lx Ly 1 0 1 = periodicDampedHeatForm Lx Ly := by
  ext g v
  simp only [periodicConstantDiffusionForm_apply, periodicDampedHeatForm_apply, one_mul, zero_mul, add_zero]
  exact (add_assoc _ _ _).symm

set_option maxHeartbeats 4000000 in
/-- A positive constant diffusivity and constant drift give a zero-trace
solution for real damped periodic diffusion and any Bochner L²(H⁻¹) source.
The weak equation holds on each initial interval against every H¹ test. -/
theorem exists_periodic_damped_diffusion_energy {Lx Ly T : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T)
    (κ β : ℝ) (hκ : 0 < κ)
    (f : ℝ → periodicSobolevHminusOne Lx Ly) (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    let E := PeriodicRectangleL2 Lx Ly
    ∃ (u : ℝ → E) (g : ℝ → periodicSobolevH1 Lx Ly),
      ContinuousOn u (Icc 0 T) ∧ u 0 = 0 ∧ MemLp g 2 μ ∧
      (∀ᵐ s ∂μ, (g s).val.1 = u s) ∧ MemLp (fun s => f s - periodicConstantDiffusionForm Lx Ly κ β 1 (g s)) 2 μ ∧
      ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
        ⟪v.val.1,u t⟫_ℝ = ∫ s in 0..t, (f s - periodicConstantDiffusionForm Lx Ly κ β 1 (g s)) v := by
  intro μ E
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let C := Complex.ofRealCLM.compLpL 2 ν
  let R := Complex.reCLM.compLpL 2 ν
  let V := periodicSobolevHminusOne Lx Ly
  let _ : NormedAddCommGroup V :=
    inferInstanceAs (NormedAddCommGroup (periodicSobolevH1 Lx Ly →L[ℝ] ℝ))
  let _ : NormedSpace ℝ V :=
    inferInstanceAs (NormedSpace ℝ (periodicSobolevH1 Lx Ly →L[ℝ] ℝ))
  obtain ⟨B,U,X,Y,G,hB,cU,hzero,iU,iX,iY,iG,eG,hweak⟩ :=
    exists_periodic_damped_heat_fields hx hy hT κ β hκ f hf
  let u := fun s => R (U s)
  refine ⟨u,G,R.continuous.comp_continuousOn cU,?_,iG,?_,?_,?_⟩
  · change R (U 0) = 0
    rw [hzero,map_zero]
  · exact eG.mono (fun _ hs => congrArg Prod.fst hs)
  · have ig : MemLp (periodicConstantDiffusionForm Lx Ly κ β 1 ∘ G) 2 μ :=
      ContinuousLinearMap.comp_memLp' (𝕜 := ℝ) (𝕜' := ℝ) (F := V)
        (σ := RingHom.id ℝ) (periodicConstantDiffusionForm Lx Ly κ β 1) iG
    exact hf.sub ig
  intro t ht v
  have hw := hweak t ht (C v.val.1) (C v.val.2.1) (C v.val.2.2)
    (fun i => (periodicSobolevH1_fourier_tests hx hy v i).1)
    (fun i => (periodicSobolevH1_fourier_tests hx hy v i).2)
  let F₀ := fun s => C ((B (f s)).1) - U s
  let F₁ := fun s => κ • X s + β • U s - C ((B (f s)).2.1)
  let F₂ := fun s => κ • Y s - C ((B (f s)).2.2)
  let L₀ := innerSL ℂ (C v.val.1)
  let L₁ := innerSL ℂ (C v.val.2.1)
  let L₂ := innerSL ℂ (C v.val.2.2)
  let F := fun s => L₀ (F₀ s) - L₁ (F₁ s) - L₂ (F₂ s)
  have iB : MemLp (B ∘ f) 2 μ := B.comp_memLp' hf
  let p := ContinuousLinearMap.fst ℝ E (E × E)
  let q := ContinuousLinearMap.snd ℝ E (E × E)
  have i₀ : MemLp F₀ 2 μ := ((C.comp p).comp_memLp' iB).sub iU
  have i₁ : MemLp F₁ 2 μ := ((iX.const_smul κ).add (iU.const_smul β)).sub
      ((C.comp ((ContinuousLinearMap.fst ℝ E E).comp q)).comp_memLp' iB)
  have i₂ : MemLp F₂ 2 μ := (iY.const_smul κ).sub ((C.comp ((ContinuousLinearMap.snd ℝ E E).comp q)).comp_memLp' iB)
  have iF : IntegrableOn F (Ioc 0 T) volume :=
    (((L₀.comp_memLp' i₀).sub (L₁.comp_memLp' i₁)).sub (L₂.comp_memLp' i₂)).integrable (by norm_num)
  have iFt : IntervalIntegrable F volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact iF.mono_set (Ioc_subset_Ioc_right ht.2)
  change ⟪C v.val.1,U t⟫_ℂ = ∫ s in 0..t, F s at hw
  calc
    ⟪v.val.1,u t⟫_ℝ = (⟪C v.val.1,U t⟫_ℂ).re := (re_inner_complexify_Lp ν _ _).symm
    _ = ∫ s in 0..t, (F s).re := by
      rw [hw]
      exact (Complex.reCLM.intervalIntegral_comp_comm iFt).symm
    _ = _ := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht.1]
      have h := ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)) eG
      filter_upwards [h] with s hs
      change (⟪C v.val.1,F₀ s⟫_ℂ - ⟪C v.val.2.1,F₁ s⟫_ℂ - ⟪C v.val.2.2,F₂ s⟫_ℂ).re =
        (f s - periodicConstantDiffusionForm Lx Ly κ β 1 (G s)) v
      rw [Complex.sub_re, Complex.sub_re, re_inner_complexify_Lp, re_inner_complexify_Lp,
        re_inner_complexify_Lp, sub_apply, periodicConstantDiffusionForm_apply, hs, hB]
      simp only [F₀,F₁,F₂, map_sub, map_add, map_smul]
      rw [re_compLpL_ofReal, re_compLpL_ofReal, re_compLpL_ofReal]
      simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
      simp only [real_inner_comm v.val.1, real_inner_comm v.val.2.1, real_inner_comm v.val.2.2]
      ring

set_option maxHeartbeats 4000000 in
/-- Energy existence for real damped periodic heat with arbitrary Bochner
L²(H⁻¹) forcing and zero initial trace. The weak equation is integrated on
each initial interval and holds for every test in the actual periodic H¹. -/
theorem exists_periodic_damped_heat_energy {Lx Ly T : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (hT : 0 ≤ T)
    (f : ℝ → periodicSobolevHminusOne Lx Ly) (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    let μ := volume.restrict (Ioc 0 T)
    let E := PeriodicRectangleL2 Lx Ly
    ∃ (u : ℝ → E) (g : ℝ → periodicSobolevH1 Lx Ly),
      ContinuousOn u (Icc 0 T) ∧ u 0 = 0 ∧ MemLp g 2 μ ∧
      (∀ᵐ s ∂μ, (g s).val.1 = u s) ∧ MemLp (fun s => f s - periodicDampedHeatForm Lx Ly (g s)) 2 μ ∧
      ∀ t ∈ Icc 0 T, ∀ v : periodicSobolevH1 Lx Ly,
        ⟪v.val.1,u t⟫_ℝ = ∫ s in 0..t, (f s - periodicDampedHeatForm Lx Ly (g s)) v := by
  rw [← periodicConstantDiffusionForm_unit_damped]
  exact exists_periodic_damped_diffusion_energy hx hy hT 1 0 zero_lt_one f hf

end DufetelleMath.MathematicalFinance
