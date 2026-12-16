import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

/-! Coercivity of a centered integral after changing the reference density. -/

open Filter MeasureTheory

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

private theorem integral_sub_mul_add_mul
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f g h : Y → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (a b : ℝ) :
    (∫ y, f y-a*g y+b*h y ∂μ) =
      (∫ y, f y ∂μ)-a*(∫ y, g y ∂μ)+b*(∫ y, h y ∂μ) := calc
  _ = (∫ y, f y-a*g y ∂μ) + ∫ y, b*h y ∂μ := integral_add (hf.sub (hg.const_mul a)) (hh.const_mul b)
  _ = _ := by rw [integral_sub hf (hg.const_mul a),integral_const_mul,integral_const_mul]

/-- A square likelihood-ratio moment controls the loss from changing
the centering law. The `J-1` coefficient keeps the exact coercivity
factor `J` after adding back the active mean. -/
theorem tiltedDensity_projection_coercivity
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (π K f : Y → ℝ) (k : ℝ)
    (hπ : Integrable π μ) (hπ₁ : (∫ y, π y ∂μ) = 1)
    (hK : Integrable K μ) (hK₁ : (∫ y, K y ∂μ) = 1)
    (hKpos : ∀ᵐ y ∂μ, 0 < K y) (hf : AEStronglyMeasurable f μ)
    (hπf : Integrable (fun y => π y*f y) μ) (hπf₀ : (∫ y, π y*f y ∂μ) = 0)
    (hKf : Integrable (fun y => K y*f y) μ) (hKf₀ : (∫ y, K y*f y ∂μ) = k)
    (hF : Integrable (fun y => K y*(f y)^2) μ)
    (hJ : Integrable (fun y => (π y)^2/K y) μ) :
    let J := ∫ y, (π y)^2/K y ∂μ
    let E := ∫ y, K y*(f y-k)^2 ∂μ
    k^2 ≤ (J-1)*E ∧ (∫ y, K y*(f y)^2 ∂μ) ≤ J*E := by
  intro J E
  let D := fun y => π y-K y
  let A := fun y => D y/Real.sqrt (K y)
  let B := fun y => Real.sqrt (K y)*(f y-k)
  have hKa : AEStronglyMeasurable (fun y => Real.sqrt (K y)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hK.aestronglyMeasurable
  have hAa : AEStronglyMeasurable A μ :=
    ((hπ.aemeasurable.sub hK.aemeasurable).div hKa.aemeasurable).aestronglyMeasurable
  have hBa : AEStronglyMeasurable B μ := hKa.mul (hf.sub aestronglyMeasurable_const)
  let j := fun y => (π y)^2/K y-(2:ℝ)*π y+K y
  let e := fun y => K y*(f y)^2-(2*k)*(K y*f y)+k^2*K y
  have hAeq : (fun y => (A y)^2) =ᵐ[μ] j := hKpos.mono fun y hy => by
    change ((π y-K y)/Real.sqrt (K y))^2 = _
    rw [div_pow,Real.sq_sqrt hy.le]
    dsimp only [j]
    field_simp [hy.ne']
    ring
  have hBeqAE : (fun y => (B y)^2) =ᵐ[μ] e := hKpos.mono fun y hy => by
    change (Real.sqrt (K y)*(f y-k))^2 = _
    rw [mul_pow,Real.sq_sqrt hy.le]
    dsimp only [e]
    ring
  have hj : Integrable j μ :=
    ((hJ.sub (hπ.const_mul 2)).add hK)
  have he : Integrable e μ :=
    ((hF.sub (hKf.const_mul (2*k))).add (hK.const_mul (k^2)))
  have hA₂ := (memLp_two_iff_integrable_sq hAa).mpr (hj.congr hAeq.symm)
  have hB₂ := (memLp_two_iff_integrable_sq hBa).mpr (he.congr hBeqAE.symm)
  have hAabs : MemLp (fun y => |A y|) 2 μ := MemLp.ae_eq (ae_of_all _ fun _ => rfl) hA₂.abs
  have hBabs : MemLp (fun y => |B y|) 2 μ := MemLp.ae_eq (ae_of_all _ fun _ => rfl) hB₂.abs
  have hIntJ : (∫ y, (A y)^2 ∂μ) = J-1 := by
    rw [integral_congr_ae hAeq]
    change (∫ y, (π y)^2/K y-2*π y+K y ∂μ) = _
    have h := integral_sub_mul_add_mul hJ hπ hK (2 : ℝ) 1
    rw [hπ₁,hK₁] at h
    simpa only [one_mul] using h.trans (by dsimp only [J]; ring)
  have hEeq : (fun y => (B y)^2) =ᵐ[μ] fun y => K y*(f y-k)^2 := hKpos.mono fun y hy => by
    change (Real.sqrt (K y)*(f y-k))^2 = _
    rw [mul_pow,Real.sq_sqrt hy.le]
  have hIntE : (∫ y, (B y)^2 ∂μ) = E := integral_congr_ae hEeq
  have hE' : E = (∫ y, K y*(f y)^2 ∂μ)-k^2 := by
    rw [← hIntE,integral_congr_ae hBeqAE]
    change (∫ y, K y*(f y)^2-(2*k)*(K y*f y)+k^2*K y ∂μ) = _
    rw [integral_sub_mul_add_mul hF hKf hK,hKf₀,hK₁]
    ring
  have hAB : (fun y => A y * B y) =ᵐ[μ]
      fun y => π y*f y-K y*f y-(k*π y-k*K y) := hKpos.mono fun y hy => by
    change (π y-K y)/Real.sqrt (K y)*(Real.sqrt (K y)*(f y-k)) = _
    field_simp [(Real.sqrt_pos.mpr hy).ne']
  have hKexp : (∫ y, A y*B y ∂μ) = -k := by
    rw [integral_congr_ae hAB]
    calc
      _ = (∫ y, π y*f y-K y*f y ∂μ)-(∫ y, k*π y-k*K y ∂μ) :=
        integral_sub (hπf.sub hKf) ((hπ.const_mul k).sub (hK.const_mul k))
      _ = _ := by
        rw [integral_sub hπf hKf,integral_sub (hπ.const_mul k) (hK.const_mul k),
          integral_const_mul,integral_const_mul,hπf₀,hKf₀,hπ₁,hK₁]
        ring
  have hCS : (∫ y, |A y| * |B y| ∂μ) ≤
      Real.sqrt (∫ y, (A y)^2 ∂μ)*Real.sqrt (∫ y, (B y)^2 ∂μ) := by
    simpa only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
        (ae_of_all μ fun y => abs_nonneg (A y)) (ae_of_all μ fun y => abs_nonneg (B y))
        (by simpa using hAabs) (by simpa using hBabs)
  have hAbs : |k| ≤ Real.sqrt (∫ y, (A y)^2 ∂μ)*Real.sqrt (∫ y, (B y)^2 ∂μ) := calc
    _ = |∫ y, A y*B y ∂μ| := by rw [hKexp,abs_neg]
    _ ≤ ∫ y, |A y*B y| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := by simp_rw [abs_mul]; exact hCS
  have hSq := pow_le_pow_left₀ (abs_nonneg k) hAbs 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),hIntJ,hIntE] at hSq
  exact ⟨hSq,by linarith only [hE',hSq]⟩

/-- A tilted residual that annihilates all centered indicator tests and
has zero reference mean vanishes. The centered identities first identify
it as a scalar times the inverse tilt. -/
theorem ae_eq_zero_of_tilted_centered_tests
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (factor : Y → ℝ) {tilt : ℝ}
    (residual : Y → ℝ) (hres : Integrable residual μ)
    (hweighted : Integrable (fun y => Real.exp (tilt * factor y) * residual y) μ)
    (hmean : ∫ y, residual y ∂μ = 0)
    (hcenter : ∀ s : Set Y, MeasurableSet s →
      (∫ y, (s.indicator (fun _ => (1 : ℝ)) y - (μ s).toReal) *
        (Real.exp (tilt * factor y) * residual y) ∂μ) = 0) :
    residual =ᵐ[μ] 0 := by
  let w (y : Y) := Real.exp (tilt * factor y) * residual y
  let c := ∫ y, w y ∂μ
  have hwEq : w =ᵐ[μ] fun _ => c := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq w _ hweighted (integrable_const c) ?_
    intro s hs _
    have he := hcenter s hs
    change (∫ y, (s.indicator (fun _ => (1 : ℝ)) y - (μ s).toReal) * w y ∂μ) = 0 at he
    have hpoint (y : Y) : (s.indicator (fun _ => (1 : ℝ)) y - (μ s).toReal) * w y =
        s.indicator w y - (μ s).toReal * w y := by
      rw [sub_mul]
      congr 1
      by_cases hy : y ∈ s <;> simp [hy]
    simp_rw [hpoint] at he
    rw [integral_sub (hweighted.indicator hs) (hweighted.const_mul _),
      integral_indicator hs, integral_const_mul] at he
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
    exact sub_eq_zero.mp he
  have hrEq : residual =ᵐ[μ] fun y => c * Real.exp (-(tilt * factor y)) := by
    filter_upwards [hwEq] with y hy
    change Real.exp (tilt * factor y) * residual y = c at hy
    rw [← hy, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hc : c = 0 := by
    by_contra hc'
    have he : Integrable (fun y => Real.exp (-(tilt * factor y))) μ := by
      have h := (hres.congr hrEq).const_mul c⁻¹
      convert h using 1
      funext y
      rw [← mul_assoc, inv_mul_cancel₀ hc', one_mul]
    have hpos : 0 < ∫ y, Real.exp (-(tilt * factor y)) ∂μ :=
      integral_exp_pos he
    have hEq := integral_congr_ae hrEq
    rw [hmean, integral_const_mul] at hEq
    exact (mul_ne_zero hc' hpos.ne') hEq.symm
  change residual =ᵐ[μ] (fun _ => 0)
  simpa only [hc, zero_mul] using hrEq

end DufetelleMath.MeasureTheory
