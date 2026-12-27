/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarParametrixGaussianLower
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Uniform compact-strip lower bounds under common scalar ellipticity
and spatial Lipschitz bounds, as used for expanding tori in Lemma 15.3. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace LSV

/-- All lifted kernels with the same quantitative local transition
budgets have one positive lower bound on each compact strip. -/
theorem scalar_kernel_family_compact_lower
    {ι : Type*} [Nonempty ι]
    (k : ι → ℝ → ℝ → ℝ → ℝ → ℝ) (T τ r c : ℝ)
    (h : ∀ i, ScalarKernelQuantitativeHypotheses (k i) T τ r c)
    (δ R S : ℝ) (hδ : 0 < δ) (hR : 0 ≤ R) (hS : 0 ≤ S) (hT : 0 < T) :
    ∃ b : ℝ, 0 < b ∧ ∀ i t, t ∈ Icc δ T →
      ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-S) S, b ≤ k i 0 t y x := by
  let γ := min 1 (c * r / 2)
  let d := Classical.arbitrary ι
  have hc := (h d).local_constant_pos
  have hr := (h d).radius_pos
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hlog : Real.log γ ≤ 0 := Real.log_nonpos hγ.le (min_le_left _ _)
  let M := 1 + T / τ + 4 * (R + S)^2 / (r^2 * δ)
  let b := c / Real.sqrt T * Real.exp (Real.log γ * M)
  refine ⟨b,by dsimp [b]; positivity,?_⟩
  intro i t ht x hx y hy
  have ht₀ := hδ.trans_le ht.1
  have hd : |y-x| ≤ R+S := (abs_sub _ _).trans (by
    linarith [abs_le.mpr hx,abs_le.mpr hy])
  have hz : 4 * |y-x|^2 / (r^2*t) ≤ 4 * (R+S)^2 / (r^2*δ) := by
    have hn : 4 * |y-x|^2 ≤ 4 * (R+S)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd 2) (by norm_num)
    refine (div_le_div_of_nonneg_right hn (by positivity : 0 ≤ r^2*t)).trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left ht.1 (sq_nonneg r)
  have hM : 1 + T/τ + 4 * |y-x|^2 / (r^2*t) ≤ M :=
    add_le_add (le_refl _) hz
  have hb : c / Real.sqrt T ≤ c / Real.sqrt t :=
    div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr ht₀) (Real.sqrt_le_sqrt ht.2)
  have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hM hlog)
  have hchain := (h i).global_exponential_lower 0 t y x le_rfl ht₀ ht.2
  rw [sub_zero] at hchain
  exact (mul_le_mul hb hex (Real.exp_pos _).le (by positivity)).trans hchain

/-- An application to a family of signed parametrix kernels whose
transition identities are already identified. The constant is uniform
because the quantitative budgets depend only on the common H1 bounds. -/
theorem scalarSignedParametrix_family_compact_lower
    {ι : Type*} [Nonempty ι]
    (a : ι → ℝ × ℝ → ℝ) (ha : ∀ i, Measurable (a i)) (lo hi T : ℝ)
    (hlo : 0 < lo) (hhi : 0 < hi) (hT : 0 < T)
    (hb : ∀ i, ∀ t ∈ Icc 0 T, ∀ x, lo ≤ a i (t,x) ∧ a i (t,x) ≤ hi)
    (L : ℝ≥0) (hL : ∀ i, ∀ t ∈ Icc 0 T, LipschitzWith L (fun x => a i (t,x)))
    (hs : ∀ i s t, 0 ≤ s → s < t → t ≤ T → ∀ x y,
      0 ≤ scalarSignedParametrix (a i) ((s,t),(x,y)))
    (hck : ∀ i s u t, 0 ≤ s → s < u → u < t → t ≤ T → ∀ x y,
      scalarSignedParametrix (a i) ((s,t),(x,y)) =
        ∫ z, scalarSignedParametrix (a i) ((s,u),(x,z)) *
          scalarSignedParametrix (a i) ((u,t),(z,y)))
    (δ R S : ℝ) (hδ : 0 < δ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∃ c : ℝ, 0 < c ∧ ∀ i t, t ∈ Icc δ T →
      ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-S) S,
        c ≤ scalarSignedParametrix (a i) ((0,t),(y,x)) :=
  scalar_kernel_family_compact_lower (fun i s t x y => scalarSignedParametrix (a i) ((s,t),(x,y)))
    T (scalarSignedNearDiagonalTime lo hi T 1 L) 1 (scalarFrozenNearDiagonalConstant lo hi T 1 / 2)
    (fun i => scalarSignedParametrix_quantitative_chaining
      (a i) (ha i) lo hi T hlo hhi (hb i) L (hL i) (hs i) (hck i))
    δ R S hδ hR hS hT

/-- If the initial laws converge narrowly, their mass in one bounded
interval has a positive uniform lower bound on a tail. This suffices
for the lifted marginal bound independently of any initial moment. -/
theorem scalar_kernel_mixtures_uniform_compact_lower
    (k : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (T τ r c : ℝ)
    (h : ∀ i, ScalarKernelQuantitativeHypotheses (k i) T τ r c)
    (μn : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hμ : Tendsto μn atTop (𝓝 μ))
    (hInt : ∀ n t, t ∈ Ioc 0 T → ∀ x, Integrable (fun y => k n 0 t y x) (μn n : Measure ℝ))
    (δ R : ℝ) (hδ : 0 < δ) (hR : 0 ≤ R) (hT : 0 < T) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc δ T, ∀ x ∈ Icc (-R) R,
      c₀ ≤ ∫ y, k n 0 t y x ∂(μn n : Measure ℝ) := by
  obtain ⟨N,hN⟩ := exists_pos_ball (μ := (μ : Measure ℝ)) (0 : ℝ)
    (by intro he; simpa [he] using (measure_univ (μ := (μ : Measure ℝ))))
  let U := Metric.ball (0 : ℝ) N
  obtain ⟨m,hm₀,hmU⟩ := exists_between hN
  have hmTop : m ≠ ∞ := (lt_of_lt_of_le hmU le_top).ne
  have hm : 0 < m.toReal := ENNReal.toReal_pos hm₀.ne' hmTop
  have hmass := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
    (show IsOpen U from Metric.isOpen_ball)
  have hMassN := eventually_lt_of_lt_liminf (hmU.trans_le hmass)
  obtain ⟨b,hb,hbK⟩ := scalar_kernel_family_compact_lower k T τ r c h δ R N hδ hR (by positivity) hT
  refine ⟨b * m.toReal,mul_pos hb hm,?_⟩
  filter_upwards [hMassN] with n hn
  intro t ht x hx
  have ht' : t ∈ Ioc 0 T := ⟨hδ.trans_le ht.1,ht.2⟩
  have hpoint (y : ℝ) (hy : y ∈ U) : b ≤ k n 0 t y x := by
    have hh : |y| < (N : ℝ) := by simpa [U,Metric.mem_ball,Real.dist_eq] using hy
    exact hbK n t ht x hx y (abs_le.mp hh.le)
  have hi := hInt n t ht' x
  have hbm : m.toReal ≤ (μn n : Measure ℝ).real U :=
    ENNReal.toReal_mono (measure_ne_top _ _) hn.le
  calc
    _ ≤ b * (μn n : Measure ℝ).real U := mul_le_mul_of_nonneg_left hbm hb.le
    _ = ∫ _ in U, b ∂(μn n : Measure ℝ) := by rw [setIntegral_const]; simp [smul_eq_mul,mul_comm]
    _ ≤ ∫ y in U, k n 0 t y x ∂(μn n : Measure ℝ) :=
      setIntegral_mono_on (integrable_const b).integrableOn hi.integrableOn
        Metric.isOpen_ball.measurableSet hpoint
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ (fun y => (h n).nonneg 0 t le_rfl ht'.1 ht'.2 y x))

end LSV
