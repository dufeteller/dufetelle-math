import DufetelleMath.MathematicalFinance.PeriodicDualRepresentation
import DufetelleMath.MathematicalFinance.TangentFourierSobolev
import Foundations.Analysis.DampedFourierDiffusion

/-! The Fourier construction of damped heat flow for a periodic H⁻¹ source. -/

open MeasureTheory Set LSV LSV.CommonMarginal intervalIntegral
open scoped InnerProductSpace ComplexConjugate

namespace DufetelleMath.MathematicalFinance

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
    Analysis.exists_damped_fourier_diffusion b hT (L₀ ∘ f) ((-L₁) ∘ f) ((-L₂) ∘ f) c d hc hd i₀ i₁ i₂
  obtain ⟨G,hG,eG⟩ := exists_memLp_periodicSobolevH1_of_fourier μ hx hy U X Y hU hX hY hgrad
  refine ⟨B,U,X,Y,G,hB,cU,hzero,hG,eG,?_⟩
  intro t ht w x y hwx hwy
  rw [hweak t ht w x y hwx hwy]
  apply intervalIntegral.integral_congr
  intro s _
  change ⟪w,C ((B (f s)).1) - U s⟫_ℂ -
      ⟪x,-C ((B (f s)).2.1) + X s⟫_ℂ - ⟪y,-C ((B (f s)).2.2) + Y s⟫_ℂ = _
  rw [neg_add_eq_sub, neg_add_eq_sub]

end DufetelleMath.MathematicalFinance
