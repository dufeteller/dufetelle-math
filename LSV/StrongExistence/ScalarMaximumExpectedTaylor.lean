/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarMaximumTaylor

/-! The expected Taylor expansion of the smoothed maximum along a
deterministic mesh. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV

/-- Along a mesh with vanishing expected cubic variation, the expected
first- and second-order terms of the smoothed maximum converge to its
expected increment. -/
theorem smoothScalarMaximum_expected_taylor_sums
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Icc (0 : ℝ) T → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (R : ℝ) (hR : 0 ≤ R) (hb : ∀ᵐ ξ ∂ μ, ∀ t, |X t ξ| ≤ R ∧ |Y t ξ| ≤ R)
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (ε : ℝ) (hε : 0 < ε) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    let τ := uniformIntervalSubdivision s t hst
    let Δ := fun (Z : Icc (0 : ℝ) T → Ω → ℝ) n k ξ => Z (τ n (k+1)) ξ-Z (τ n k) ξ
    let M := fun u ξ => smoothScalarMaximum ε (X u ξ) (Y u ξ)
    let W := fun u ξ => smoothScalarMaximumWeight ε (X u ξ) (Y u ξ)
    let L := fun u ξ a b => W u ξ*a+(1-W u ξ)*b
    let Q := fun u ξ a b =>
      deriv φ (M u ξ)*deriv (deriv (smoothAbsolute ε)) (X u ξ-Y u ξ)*(a-b)^2/4 +
      deriv (deriv φ) (M u ξ)*(L u ξ a b)^2/2
    (Tendsto (fun n => ∫ ξ, ∑ k ∈ Finset.range (n+1), (|Δ X n k ξ|+|Δ Y n k ξ|)^3 ∂ μ)
      atTop (𝓝 0)) →
    Tendsto (fun n => ∫ ξ, ∑ k ∈ Finset.range (n+1),
      (deriv φ (M (τ n k) ξ)*L (τ n k) ξ (Δ X n k ξ) (Δ Y n k ξ) +
        Q (τ n k) ξ (Δ X n k ξ) (Δ Y n k ξ)) ∂ μ)
      atTop (𝓝 ((∫ ξ, φ (M t ξ) ∂ μ)-(∫ ξ, φ (M s ξ) ∂ μ))) := by
  intro τ Δ M W L Q hCube
  obtain ⟨C,hC,hTail⟩ := smoothScalarMaximum_test_taylor ε hε φ hφ R hR
  let Z := fun n k ξ => deriv φ (M (τ n k) ξ)*L (τ n k) ξ (Δ X n k ξ) (Δ Y n k ξ) +
    Q (τ n k) ξ (Δ X n k ξ) (Δ Y n k ξ)
  let H := fun n k ξ => φ (M (τ n (k+1)) ξ)-φ (M (τ n k) ξ)-Z n k ξ
  let S := fun u v (ξ : Ω) => ((X u ξ,Y u ξ),(X v ξ,Y v ξ))
  let J := Icc (-R) R ×ˢ Icc (-R) R
  have hbox (u v : Icc (0 : ℝ) T) :
      ∀ᵐ ξ ∂ μ, S u v ξ ∈ J ×ˢ J := by
    filter_upwards [hb] with ξ hw
    exact ⟨⟨abs_le.mp (hw u).1,abs_le.mp (hw u).2⟩,⟨abs_le.mp (hw v).1,abs_le.mp (hw v).2⟩⟩
  have hSm (u v : Icc (0 : ℝ) T) : Measurable (S u v) :=
    ((hX u).prodMk (hY u)).prodMk ((hX v).prodMk (hY v))
  have hcomp {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : Continuous f) (u v : Icc (0 : ℝ) T) :
      Integrable (fun ξ => f (S u v ξ)) μ := by
    have hcJ : IsCompact J := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B,hB⟩ := ((hcJ.prod hcJ).image hf).isBounded.exists_norm_le
    exact (integrable_const B).mono' (hf.measurable.comp (hSm u v)).aestronglyMeasurable
      ((hbox u v).mono (fun ξ hw => hB _ ⟨S u v ξ,hw,rfl⟩))
  let m := fun z : ℝ × ℝ => smoothScalarMaximum ε z.1 z.2
  let w := fun z : ℝ × ℝ => smoothScalarMaximumWeight ε z.1 z.2
  have hm : Continuous m := by
    have hs := (smoothAbsolute_contDiff ε hε).continuous
    dsimp only [m,smoothScalarMaximum]
    fun_prop
  have ha := smoothAbsolute_contDiff ε hε
  have ha' : ContDiff ℝ 1 (deriv (smoothAbsolute ε)) := ContDiff.deriv' (n := 1) ha
  have hw : Continuous w := by
    have hs : Continuous (deriv (smoothAbsolute ε)) := ha'.continuous
    dsimp only [w,smoothScalarMaximumWeight]
    fun_prop
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ' : ContDiff ℝ 1 (deriv φ) := ContDiff.deriv' (n := 1) hφ₂
  have hψ₁ : Continuous (deriv φ) := hφ'.continuous
  have hψ₂ : Continuous (deriv (deriv φ)) := hφ'.continuous_deriv (by norm_num)
  have hψa : Continuous (deriv (deriv (smoothAbsolute ε))) := ha'.continuous_deriv (by norm_num)
  let f := fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
    let a := z.2.1-z.1.1
    let b := z.2.2-z.1.2
    let d := w z.1*a+(1-w z.1)*b
    deriv φ (m z.1)*d +
      (deriv φ (m z.1)*deriv (deriv (smoothAbsolute ε)) (z.1.1-z.1.2)*(a-b)^2/4 +
        deriv (deriv φ) (m z.1)*d^2/2)
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hZ (n k : ℕ) : Integrable (Z n k) μ := hcomp hf _ _
  have hEnd (u : Icc (0 : ℝ) T) : Integrable (fun ξ => φ (M u ξ)) μ :=
    hcomp ((hφ.continuous.comp hm).comp continuous_fst) u u
  have hH (n k : ℕ) : Integrable (H n k) μ := ((hEnd _).sub (hEnd _)).sub (hZ n k)
  have hAbs (n k : ℕ) : Integrable (fun ξ => (|Δ X n k ξ|+|Δ Y n k ξ|)^3) μ := by
    apply hcomp (f := fun z => (|z.2.1-z.1.1|+|z.2.2-z.1.2|)^3) (by fun_prop)
  have hB (n : ℕ) : ∀ᵐ ξ ∂ μ, |∑ k ∈ Finset.range (n+1), H n k ξ| ≤
      C*∑ k ∈ Finset.range (n+1), (|Δ X n k ξ|+|Δ Y n k ξ|)^3 := by
    filter_upwards [hb] with ξ hξ
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hv := hTail (X (τ n k) ξ) (Y (τ n k) ξ) (X (τ n (k+1)) ξ) (Y (τ n (k+1)) ξ)
      (hξ _).1 (hξ _).2 (hξ _).1 (hξ _).2
    change |φ (M (τ n (k+1)) ξ) - φ (M (τ n k) ξ) -
      deriv φ (M (τ n k) ξ)*L (τ n k) ξ (Δ X n k ξ) (Δ Y n k ξ) -
      Q (τ n k) ξ (Δ X n k ξ) (Δ Y n k ξ)| ≤ _ at hv
    simpa only [H,Z,sub_add_eq_sub_sub] using hv
  have hErr : Tendsto (fun n => ∫ ξ, ∑ k ∈ Finset.range (n+1), H n k ξ ∂ μ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _
      (by simpa only [mul_zero] using hCube.const_mul C)
    intro n
    calc
      _ ≤ ∫ ξ, |∑ k ∈ Finset.range (n+1), H n k ξ| ∂ μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := μ) (fun ξ => ∑ k ∈ Finset.range (n+1), H n k ξ)
      _ ≤ ∫ ξ, C*∑ k ∈ Finset.range (n+1), (|Δ X n k ξ|+|Δ Y n k ξ|)^3 ∂ μ :=
        integral_mono_ae (integrable_finsetSum _ (fun k _ => hH n k)).abs
          ((integrable_finsetSum _ (fun k _ => hAbs n k)).const_mul _) (hB n)
      _ = _ := integral_const_mul _ _
  let target := (∫ ξ, φ (M t ξ) ∂ μ)-(∫ ξ, φ (M s ξ) ∂ μ)
  have hEq (n : ℕ) : target-(∫ ξ, ∑ k ∈ Finset.range (n+1), H n k ξ ∂ μ) =
      ∫ ξ, ∑ k ∈ Finset.range (n+1), Z n k ξ ∂ μ := by
    have he (ξ : Ω) : (∑ k ∈ Finset.range (n+1), H n k ξ) =
        φ (M t ξ)-φ (M s ξ)-∑ k ∈ Finset.range (n+1), Z n k ξ := by
      simp only [H,Finset.sum_sub_distrib]
      rw [← Finset.sum_sub_distrib (f := fun k => φ (M (τ n (k+1)) ξ))
        (g := fun k => φ (M (τ n k) ξ)),
        Finset.sum_range_sub (fun k => φ (M (τ n k) ξ)) (n+1)]
      simp only [τ,uniformIntervalSubdivision_end,uniformIntervalSubdivision_zero]
    simp_rw [he]
    have hi : Integrable (fun ξ => φ (M t ξ)-φ (M s ξ)) μ := (hEnd t).sub (hEnd s)
    rw [integral_sub hi (integrable_finsetSum _ (fun k _ => hZ n k)),
      integral_sub (hEnd t) (hEnd s)]
    dsimp only [target]
    ring
  simpa only [sub_zero] using (((tendsto_const_nhds (x := target)).sub hErr).congr'
    (Eventually.of_forall hEq))

end LSV
