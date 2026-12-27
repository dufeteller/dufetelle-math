/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.Compatibility
import LSV.OriginalConstructedScalarScores

/-! Compact spatial equicontinuity of the actual periodic price
marginals, derived from their uniform scalar score estimates. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff Interval
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace LSV

/-- A square-integrable derivative gives a common modulus by Young's
inequality, with a free parameter for choosing the spatial scale. -/
theorem abs_sub_le_of_derivative_square_budget
    (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    {l r x y E k : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hk : 0 < k)
    (hE : (∫ z in Icc l r, (f' z)^2) ≤ E) :
    |f x-f y| ≤ E/(2*k)+k/2*|x-y| := by
  have he : (∫ z in Ι x y, (f' z)^2) ≤ E := by
    refine (setIntegral_mono_set (hc.pow 2).integrableOn_Icc
      (ae_of_all _ (fun z => sq_nonneg (f' z))) ?_).trans hE
    have hs : Ι x y ⊆ Icc l r := by
      intro z hz
      exact ⟨(le_min hx.1 hy.1).trans hz.1.le, hz.2.trans (max_le hx.2 hy.2)⟩
    exact ae_of_all _ (fun _ hz => hs hz)
  have hpoint (z : ℝ) : |f' z| ≤ (f' z)^2/(2*k)+k/2 := by
    have h : |f' z| * (2*k) ≤ (f' z)^2+k^2 := by
      nlinarith only [sq_nonneg (|f' z|-k),sq_abs (f' z)]
    calc
      _ ≤ ((f' z)^2+k^2)/(2*k) := (le_div_iff₀ (by positivity)).2 h
      _ = _ := by field_simp
  have hi := hc.intervalIntegrable (μ := volume) x y
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => hf z) hi
  have hdiv : IntegrableOn (fun z => (f' z)^2/(2*k)) (Ι x y) :=
    ((hc.pow 2).intervalIntegrable (μ := volume) x y).def'.div_const _
  have hconst : IntegrableOn (fun _ : ℝ => k/2) (Ι x y) :=
    (continuous_const.intervalIntegrable (μ := volume) x y).def'
  have hm : (∫ z in Ι x y, ‖f' z‖) ≤ ∫ z in Ι x y, (f' z)^2/(2*k)+k/2 :=
    integral_mono hi.norm.def' (hdiv.add hconst) (fun z => by
      rw [Real.norm_eq_abs]
      exact hpoint z)
  have hlen : (volume : Measure ℝ).real (Ι x y) = |x-y| := by
    simp [uIoc, measureReal_def, Real.volume_Ioc, max_sub_min_eq_abs,abs_sub_comm y x]
  rw [integral_add hdiv hconst,integral_div,setIntegral_const,hlen,smul_eq_mul] at hm
  have hn := intervalIntegral.norm_integral_le_integral_norm_uIoc (f := f') (μ := volume) (a := x) (b := y)
  rw [hft,Real.norm_eq_abs,abs_sub_comm (f y) (f x)] at hn
  exact hn.trans (hm.trans (by
    rw [mul_comm |x-y| (k/2)]
    exact add_le_add (div_le_div_of_nonneg_right he (by positivity : 0 ≤ 2*k)) le_rfl))

namespace OriginalLSVCoefficientValues

/-- The uniform Fisher bound on the actual torus slice controls the
spatial variation of the square root throughout its cell. -/
theorem scalarClassicalDensity_sqrt_uniform_modulus (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (δ e : ℝ) (hδ : 0 < δ) (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, ∀ lam : ℝ, ∀ hlam : 0≤lam,
      ∀ μ₀ : ProbabilityMeasure (ℝ × ℝ), ∀ t ∈ Icc δ d.T,
      let q := (d.scalarClassicalDensity hT n lam hlam μ₀).jet 0
      ∀ x ∈ Icc 0 (2*driftTorusRadius n), ∀ y ∈ Icc 0 (2*driftTorusRadius n),
        |x-y| < r → |Real.sqrt (q (t,x))-Real.sqrt (q (t,y))| < e := by
  obtain ⟨C,hC,hscore⟩ := d.scalarClassicalDensity_uniform_scores hT K 2 hK (by norm_num)
    D DD hDm hDDm hb hsec
  let E := C*(1+1/δ)/4
  have hE₀ : 0 ≤ E := by dsimp [E]; positivity
  let k := (E+1)/e
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨e/k,by positivity,?_⟩
  intro n lam hlam μ₀ t ht q x hx y hy hxy
  let g := d.scalarClassicalDensity hT n lam hlam μ₀
  let f := fun z => Real.sqrt (q (t,z))
  let f' := fun z => g.jet 1 (t,z)/(2*f z)
  have ht' : t ∈ Ioc 0 d.T := ⟨hδ.trans_le ht.1,ht.2⟩
  have hpos (z : ℝ) : 0 < q (t,z) := g.positive t (Ioc_subset_Icc_self ht') z
  have hf (z : ℝ) : HasDerivAt f (f' z) z :=
    (g.spatial 0 t z).sqrt (hpos z).ne'
  have hfc : Continuous f' :=
    ((g.continuous 1).comp (continuous_const.prodMk continuous_id)).div
      (continuous_const.mul (Real.continuous_sqrt.comp
        ((g.continuous 0).comp (continuous_const.prodMk continuous_id))))
      (fun z => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hpos z)).ne')
  have hf' (z : ℝ) : (f' z)^2 = q (t,z)*|g.score (t,z)|^ (2 : ℝ)/4 := by
    rw [Real.rpow_two,sq_abs]
    dsimp only [f', f, ClassicalPeriodicScalarDensity.score]
    change (g.jet 1 (t,z)/(2*Real.sqrt (q (t,z))))^2 =
      q (t,z)*(g.jet 1 (t,z)/q (t,z))^2/4
    rw [div_pow,mul_pow,Real.sq_sqrt (hpos z).le]
    field_simp [(hpos z).ne']
    <;> ring
  have hQ : (∫ z in Icc 0 (2*driftTorusRadius n), (f' z)^2) ≤ E := by
    simp_rw [hf', integral_div]
    refine div_le_div_of_nonneg_right ((hscore n lam hlam μ₀ t ht').trans ?_) (by norm_num)
    have htδ : 1/t ≤ 1/δ := one_div_le_one_div_of_le hδ ht.1
    rw [show (2 : ℝ)/2 = 1 by norm_num,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (add_le_add_right htδ _) hC.le
  have hh := abs_sub_le_of_derivative_square_budget f f' hf hfc hx hy hk hQ
  change |f x-f y| < e
  have hkE : E < k*e := by rw [show k*e=E+1 from div_mul_cancel₀ _ he.ne']; linarith
  have hterm₁ : E/(2*k) < e/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith only [hkE])
  have hterm₂ : k/2*|x-y| < e/2 := by
    have h := (lt_div_iff₀ hk).mp hxy
    nlinarith only [h]
  exact hh.trans_lt (by linarith only [hterm₁,hterm₂])

end OriginalLSVCoefficientValues
end LSV
