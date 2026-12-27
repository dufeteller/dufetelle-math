/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ExactDualFluxDefect
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! From normalized fibre remainders to tested price remainders. -/

open MeasureTheory Filter Asymptotics
open scoped ENNReal Topology

namespace DufetelleMath.MathematicalFinance

/-- The diagonal and mixed remainders at a displaced market surface split
into the fixed-surface remainder, the product of increments, and the pure
square-root remainder. The flux values may be signed. -/
theorem marketMarkedFibreFlux_remainder_eq (k F F' L L' lF lL : ℝ) :
    (1+k)*F' - F - (lF+k*F) = (F'-F-lF)+k*(F'-F) ∧
      Real.sqrt (1+k)*L' - L - (lL+k*L/2) =
        (L'-L-lL)+(Real.sqrt (1+k)-1)*(L'-L)+(Real.sqrt (1+k)-1-k/2)*L := by
  constructor <;> ring

/-- Domination of the two market-flux remainders by the fixed-surface
remainders, the density increments and the reference mixed field. -/
theorem abs_marketMarkedFibreFlux_remainder_le {k F F' L L' lF lL : ℝ} (hk : 0 ≤ 1+k) :
    |(1+k)*F' - F - (lF+k*F)| ≤ |F'-F-lF| + |k| *|F'-F| ∧
      |Real.sqrt (1+k)*L' - L - (lL+k*L/2)| ≤ |L'-L-lL| + |k| *|L'-L| + (k^2/2)*|L| := by
  obtain ⟨hF,hL⟩ := marketMarkedFibreFlux_remainder_eq k F F' L L' lF lL
  rw [hF,hL]
  constructor
  · exact (abs_add_le ..).trans_eq (by rw [abs_mul])
  · refine (abs_add_le ..).trans ?_
    have h₁ := abs_sqrt_varianceChange_sub_one_le hk
    have h₂ : |Real.sqrt (1+k)-1-k/2| ≤ k^2 / 2 := by
      simpa only [sub_self, abs_zero, zero_div, zero_add] using abs_sqrt_varianceChange_sub_linear_le (z := k) hk
    rw [abs_mul (Real.sqrt (1+k)-1-k/2)]
    refine add_le_add ((abs_add_le ..).trans ?_) (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
    rw [abs_mul]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))

/-- Test one fibre against a bounded multiplier. The three inputs are the
fixed-surface defect, the crossed or diagonal flux increment, and the
reference flux. Choose `s = k, r = 0` for the diagonal term or the two
square-root increments for the crossed term. A CIR multiplier may already
be included in those three fields. -/
theorem integral_markedFibreMarketTest_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T R Δ L : Ω → ℝ) {k s r B₁ B₂ G C : ℝ} (hC : 0 ≤ C)
    (hs : |s| ≤ |k|) (hr : |r| ≤ k^2/2)
    (hT : AEMeasurable T μ) (hTest : ∀ᵐ x ∂μ, |T x| ≤ C)
    (hR : Integrable R μ) (hΔ : Integrable Δ μ) (hL : Integrable L μ)
    (hB₁ : (∫ x, |R x| ∂μ) ≤ B₁) (hB₂ : (∫ x, |Δ x| ∂μ) ≤ B₂)
    (hG : (∫ x, |L x| ∂μ) ≤ G) :
    let F := fun x => T x*(R x+s*Δ x+r*L x)
    Integrable F μ ∧ |∫ x, F x ∂μ| ≤ C*(B₁+|k| *B₂+(k^2/2)*G) := by
  intro F
  let rΔ := fun x => |k| *|Δ x|
  let rL := fun x => (k^2/2)*|L x|
  have hΔI : Integrable rΔ μ := hΔ.abs.const_mul _
  have hLI : Integrable rL μ := hL.abs.const_mul _
  have hB : Integrable (fun x => C*(|R x|+rΔ x+rL x)) μ :=
    ((hR.abs.add hΔI).add hLI).const_mul C
  have hMeas : AEMeasurable F μ := hT.mul
    ((hR.aemeasurable.add (aemeasurable_const.mul hΔ.aemeasurable)).add (aemeasurable_const.mul hL.aemeasurable))
  have hBound : ∀ᵐ x ∂μ, |F x| ≤ C*(|R x|+rΔ x+rL x) := by
    filter_upwards [hTest] with x hx
    change |T x*(R x+s*Δ x+r*L x)| ≤ _
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans
    apply mul_le_mul_of_nonneg_left _ hC
    refine (abs_add_le ..).trans ?_
    rw [abs_mul r]
    refine add_le_add ((abs_add_le ..).trans ?_) (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
    rw [abs_mul s]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  have hI := hB.mono' hMeas.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hBound)
  have h := integral_mono_ae hI.abs hB hBound
  rw [integral_const_mul, integral_add (f := fun x => |R x|+rΔ x) (g := rL) (hR.abs.add hΔI) hLI,
    integral_add (f := fun x => |R x|) (g := rΔ) hR.abs hΔI, integral_const_mul, integral_const_mul] at h
  have hF : |∫ x, F x ∂μ| ≤ ∫ x, |F x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
  refine ⟨hI,(hF.trans h).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  exact add_le_add (add_le_add hB₁ (mul_le_mul_of_nonneg_left hB₂ (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left hG (by positivity))

private theorem integral_abs_mul_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x| *|g x| ∂μ) ≤ Real.sqrt (∫ x, (f x)^2 ∂μ)*Real.sqrt (∫ x, (g x)^2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun x => abs_nonneg (f x)) (ae_of_all _ fun x => abs_nonneg (g x))
    (by simpa only [ENNReal.ofReal_ofNat] using (show MemLp (fun x => |f x|) 2 μ from hf.abs))
    (by simpa only [ENNReal.ofReal_ofNat] using (show MemLp (fun x => |g x|) 2 μ from hg.abs))
  simpa only [Real.rpow_two,Real.sqrt_eq_rpow,sq_abs] using h

/-- A tested remainder dominated by the normalized fibre budgets is
integrable. Its bound involves only three square-integrable increments.
Use `μ = q dt dx` to integrate the normalized price and factor displacements. -/
theorem integral_marketMarkedFibreBudget_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z zi k R : Ω → ℝ) {G : ℝ} (hG : 0 ≤ G)
    (hz : MemLp z 2 μ) (hzi : MemLp zi 2 μ) (hk : MemLp k 2 μ)
    (hR : AEStronglyMeasurable R μ)
    (hPoint : ∀ᵐ x ∂μ, |R x| ≤ (|z x|+|k x|)*|zi x| + G*(5*(z x)^2+4*(|k x| *|z x|)+(k x)^2/2)) :
    let Z := Real.sqrt (∫ x, (z x)^2 ∂μ)
    let Zi := Real.sqrt (∫ x, (zi x)^2 ∂μ)
    let K := Real.sqrt (∫ x, (k x)^2 ∂μ)
    Integrable R μ ∧ |∫ x, R x ∂μ| ≤ (Z+K)*Zi+G*(5*Z^2+4*K*Z+K^2/2) := by
  intro Z Zi K
  let d := fun x => |z x| *|zi x|
  let e := fun x => |k x| *|zi x|
  let n := fun x => |k x| *|z x|
  let z2 := fun x => (z x)^2
  let k2 := fun x => (k x)^2
  have hd : Integrable d μ := memLp_one_iff_integrable.mp (hz.abs.mul hzi.abs)
  have he : Integrable e μ := memLp_one_iff_integrable.mp (hk.abs.mul hzi.abs)
  have hn : Integrable n μ := memLp_one_iff_integrable.mp (hk.abs.mul hz.abs)
  have hz2 : Integrable z2 μ := hz.integrable_sq
  have hk2 : Integrable k2 μ := hk.integrable_sq
  have hB : Integrable (fun x => d x+e x+G*(5*z2 x+4*n x+k2 x/2)) μ :=
    (hd.add he).add ((((hz2.const_mul 5).add (hn.const_mul 4)).add (hk2.div_const 2)).const_mul G)
  have hBnd : ∀ᵐ x ∂μ, |R x| ≤ d x+e x+G*(5*z2 x+4*n x+k2 x/2) := by
    filter_upwards [hPoint] with x hx
    simpa only [d,e,n,z2,k2,add_mul] using hx
  have hRI := hB.mono' hR (by simpa only [Real.norm_eq_abs] using hBnd)
  have hM := integral_mono_ae hRI.abs hB hBnd
  rw [integral_add (f := fun x => d x+e x) (g := fun x => G*(5*z2 x+4*n x+k2 x/2))
      (hd.add he) ((((hz2.const_mul 5).add (hn.const_mul 4)).add (hk2.div_const 2)).const_mul G),
    integral_add (f := d) (g := e) hd he, integral_const_mul,
    integral_add (f := fun x => 5*z2 x+4*n x) (g := fun x => k2 x/2)
      ((hz2.const_mul 5).add (hn.const_mul 4)) (hk2.div_const 2),
    integral_add (f := fun x => 5*z2 x) (g := fun x => 4*n x) (hz2.const_mul 5) (hn.const_mul 4),
    integral_const_mul, integral_const_mul, integral_div] at hM
  have hF : |∫ x, R x ∂μ| ≤ ∫ x, |R x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm R
  have hZ : Z^2 = ∫ x, z2 x ∂μ := Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (z x))
  have hK : K^2 = ∫ x, k2 x ∂μ := Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (k x))
  refine ⟨hRI,(hF.trans hM).trans ?_⟩
  rw [← hZ,← hK,add_mul]
  refine add_le_add (add_le_add (integral_abs_mul_le_sqrt_integral_sq hz hzi)
    (integral_abs_mul_le_sqrt_integral_sq hk hzi)) (mul_le_mul_of_nonneg_left ?_ hG)
  have hNZ : 4*(∫ x, n x ∂μ) ≤ 4*K*Z := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_abs_mul_le_sqrt_integral_sq hk hz) (by norm_num)
  exact add_le_add (add_le_add (le_refl _) hNZ) (le_refl _)

private theorem norm_rpow_isLittleO_atZero {E : Type*} [NormedAddCommGroup E] {p : ℝ} (hp : 1 < p) :
    (fun h : E => ‖h‖^p) =o[𝓝 0] (fun h : E => h) := by
  have hpos : 0 < p-1 := sub_pos.mpr hp
  have hcont : Continuous fun h : E => ‖h‖^(p-1) := continuous_norm.rpow_const (fun _ => Or.inr hpos.le)
  have hlim : Tendsto (fun h : E => ‖h‖^(p-1)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,norm_zero,Real.zero_rpow hpos.ne'] using hcont.continuousAt (x := (0 : E))
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with h hh
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
  have he : ‖h‖^p = ‖h‖^(p-1)*‖h‖ := by
    rw [show p = p-1+1 by ring,
      Real.rpow_add_of_nonneg (norm_nonneg h) hpos.le zero_le_one, Real.rpow_one]
    ring_nf
  exact he.le.trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))

/-- After cancellation of the linear weak residual, a price remainder with
orders `2α`, `1+α` and `2` gives a Fréchet derivative whenever `α > 1/2`.
The linear map is the continuous candidate adjoint price sensitivity. -/
theorem hasFDerivAt_of_fibreRemainder_powers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {a : E} (D : E →L[ℝ] ℝ) {α C₁ C₂ C₃ : ℝ} (hα : 1/2 < α)
    (hBound : ∀ᶠ h in 𝓝 (0 : E), |f (a+h)-f a-D h| ≤
      C₁*‖h‖^(2*α)+C₂*‖h‖^(1+α)+C₃*‖h‖^2) : HasFDerivAt f D a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h₁ := (norm_rpow_isLittleO_atZero (E := E) (p := 2*α) (by linarith)).const_mul_left C₁
  have h₂ := (norm_rpow_isLittleO_atZero (E := E) (p := 1+α) (by linarith)).const_mul_left C₂
  have h₃ := (norm_rpow_isLittleO_atZero (E := E) (p := 2) (by norm_num)).const_mul_left C₃
  have h := (h₁.add h₂).add h₃
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [hBound,h.bound hε] with u hu hb
  rw [Real.norm_eq_abs]
  refine hu.trans ?_
  exact (le_abs_self _).trans (by simpa only [Pi.add_apply,Real.norm_eq_abs,Real.rpow_two] using hb)

/-- An adjoint sensitivity is the price derivative when the selected-law
fibre displacements have order `α > 1/2` and the relative market increment
has order one. The hypotheses give the budget after testing and cancellation
of the weak linear residual. -/
theorem hasFDerivAt_of_fibreDisplacement_rates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {a : E} (D : E →L[ℝ] ℝ) (Z Zi K : E → ℝ)
    {α A B M G : ℝ} (hα : 1/2 < α) (hG : 0 ≤ G)
    (hRates : ∀ᶠ h in 𝓝 (0 : E),
      0 ≤ Z h ∧ Z h ≤ A*‖h‖^α ∧ 0 ≤ Zi h ∧ Zi h ≤ B*‖h‖^α ∧ 0 ≤ K h ∧ K h ≤ M*‖h‖)
    (hDefect : ∀ᶠ h in 𝓝 (0 : E), |f (a+h)-f a-D h| ≤
      (Z h+K h)*Zi h+G*(5*(Z h)^2+4*K h*Z h+(K h)^2/2)) : HasFDerivAt f D a := by
  refine hasFDerivAt_of_fibreRemainder_powers D (C₁ := A*B+5*G*A^2)
    (C₂ := M*B+4*G*M*A) (C₃ := G*M^2/2) hα ?_
  filter_upwards [hRates,hDefect] with h hRate hDef
  obtain ⟨hz,hz',hzi,hzi',hk,hk'⟩ := hRate
  let r := ‖h‖
  let p := r^α
  have hzBound : 0 ≤ A*p := hz.trans hz'
  have hkBound : 0 ≤ M*r := hk.trans hk'
  have h₁ := mul_le_mul (add_le_add hz' hk') hzi' hzi (add_nonneg hzBound hkBound)
  have h₂ := pow_le_pow_left₀ hz hz' 2
  have h₃ := mul_le_mul hk' hz' hz hkBound
  have h₄ := pow_le_pow_left₀ hk hk' 2
  have hPos : 0 ≤ α := by linarith
  have hp2 : p^2 = r^(2*α) := by
    change (r^α)^2 = _
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg h), mul_comm α 2]
  have hpr : r*p = r^(1+α) := by
    change r*r^α = _
    rw [Real.rpow_add_of_nonneg (norm_nonneg h) zero_le_one hPos,Real.rpow_one]
  calc
    _ ≤ _ := hDef
    _ ≤ (A*p+M*r)*(B*p)+G*(5*(A*p)^2+4*(M*r)*(A*p)+(M*r)^2/2) := by
      refine add_le_add h₁ (mul_le_mul_of_nonneg_left ?_ hG)
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num))
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 4)))
        (div_le_div_of_nonneg_right h₄ (by norm_num))
    _ = _ := by
      change _ = (A*B+5*G*A^2)*r^(2*α)+(M*B+4*G*M*A)*r^(1+α)+(G*M^2/2)*r^2
      rw [← hp2,← hpr]
      ring

end DufetelleMath.MathematicalFinance
