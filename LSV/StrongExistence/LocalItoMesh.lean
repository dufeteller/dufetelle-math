/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarPairExpectedIncrement
import LSV.StrongExistence.SemimartingaleMeshVariation
import LSV.ScalarMomentErrorBounds

/-! Quadratic and stochastic sums used to identify a local Itô transform. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV

private theorem predictable_mul_condExp_zero {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) (s : ι) (G Z : Ω → ℝ)
    (hG : StronglyMeasurable[ℱ s] G) (hZ : Integrable Z μ)
    (hGZ : Integrable (fun w => G w * Z w) μ)
    (hz : condExp (ℱ s) μ Z =ᵐ[μ] 0) :
    condExp (ℱ s) μ (fun w => G w * Z w) =ᵐ[μ] 0 := by
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hG hGZ hZ,hz] with w hw he
  change condExp (ℱ s) μ (fun w => G w * Z w) w = G w * condExp (ℱ s) μ Z w at hw
  rw [hw,he,Pi.zero_apply,mul_zero]

theorem expected_abs_tendsto_zero_of_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ n, MemLp (Z n) 2 μ)
    (ht : Tendsto (fun n => ∫ w,(Z n w)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w,|Z n w| ∂μ) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _
    (by simpa only [Real.sqrt_zero] using ht.sqrt)
  intro n
  simpa only [abs_one,mul_one,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] using
    integral_abs_mul_le_sqrt μ (Z n) (fun _ => 1) (hZ n) (memLp_const 1)

/-- For a bounded martingale and a bounded continuous increasing clock,
the weighted differences of quadratic sums and clock increments vanish
in mean. The clock may run at an unbounded speed. -/
theorem weighted_quadratic_mesh_error
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (M A G : Icc (0 : ℝ) T → Ω → ℝ)
    (hM : Martingale M ℱ μ) (hQ : Martingale (fun t w => (M t w)^2 - A t w) ℱ μ)
    (hMc : ∀ᵐ w ∂μ, Continuous (M · w)) (hAc : ∀ᵐ w ∂μ, Continuous (A · w))
    (hG : StronglyAdapted ℱ G) (R : ℝ) (hR : 0 ≤ R)
    (hBound : ∀ᵐ w ∂μ, Monotone (A · w) ∧ ∀ t, |M t w| ≤ R ∧ |A t w| ≤ R ∧ |G t w| ≤ R)
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    let τ := uniformIntervalSubdivision s t hst
    Tendsto (fun n => ∫ w, |∑ k ∈ Finset.range (n+1), G (τ n k) w *
      ((M (τ n (k+1)) w - M (τ n k) w)^2 - (A (τ n (k+1)) w - A (τ n k) w))| ∂μ)
      atTop (𝓝 0) := by
  intro τ
  let Δ := fun (X : Icc (0 : ℝ) T → Ω → ℝ) n k w => X (τ n (k+1)) w - X (τ n k) w
  let Z := fun n k w => G (τ n k) w * ((Δ M n k w)^2 - Δ A n k w)
  let S := fun n w => ∑ k ∈ Finset.range (n+1), Z n k w
  let e := fun n w => ‖fun k : Fin (n+1) => Δ A n k w‖
  have hτ (n : ℕ) : Monotone (τ n) := uniformIntervalSubdivision_monotone s t hst n
  have hAa : StronglyAdapted ℱ A := by
    intro u
    convert ((hM.stronglyAdapted u).pow 2).sub (hQ.stronglyAdapted u) using 1
    funext w
    dsimp only [Pi.sub_apply,Pi.pow_apply]
    ring
  have hAm (u) : Measurable (A u) := ((hAa u).mono (ℱ.le u)).measurable
  have hMa (u) : MemLp (M u) 2 μ :=
    MemLp.of_bound ((hM.stronglyAdapted u).mono (ℱ.le u)).aestronglyMeasurable R
      (hBound.mono (fun _ h => by simpa only [Real.norm_eq_abs] using (h.2 u).1))
  have hi {X : Icc (0 : ℝ) T → Ω → ℝ} (hX : StronglyAdapted ℱ X) (n k : ℕ) :
      StronglyMeasurable[ℱ (τ n (k+1))] (Δ X n k) :=
    (hX _).sub ((hX _).mono (ℱ.mono (hτ n (Nat.le_succ k))))
  have hb (n k : ℕ) : ∀ᵐ w ∂μ, |Δ M n k w| ≤ 2*R ∧ |Δ A n k w| ≤ 2*R := by
    filter_upwards [hBound] with w hw
    exact ⟨(abs_sub _ _).trans (by linarith [(hw.2 (τ n (k+1))).1,(hw.2 (τ n k)).1]),
      (abs_sub _ _).trans (by linarith [(hw.2 (τ n (k+1))).2.1,(hw.2 (τ n k)).2.1])⟩
  have hZa (n k) : StronglyMeasurable[ℱ (τ n (k+1))] (Z n k) :=
    ((hG _).mono (ℱ.mono (hτ n (Nat.le_succ k)))).mul
      (((hi hM.stronglyAdapted n k).pow 2).sub (hi hAa n k))
  have hZ2 (n k) : MemLp (Z n k) 2 μ := by
    apply MemLp.of_bound ((hZa n k).mono (ℱ.le _)).aestronglyMeasurable (R*((2*R)^2+2*R))
    filter_upwards [hb n k,hBound] with w hw hh
    change ‖G (τ n k) w * ((Δ M n k w)^2 - Δ A n k w)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul (hh.2 _).2.2 ((abs_sub _ _).trans ?_) (abs_nonneg _) hR
    rw [abs_of_nonneg (sq_nonneg _)]
    have he := pow_le_pow_left₀ (abs_nonneg _) hw.1 2
    rw [sq_abs] at he
    linarith [hw.2]
  have hZz (n k) : condExp (ℱ (τ n k)) μ (Z n k) =ᵐ[μ] 0 := by
    have hm : Integrable (fun w => (Δ M n k w)^2) μ := ((hMa _).sub (hMa _)).integrable_sq
    have ha : Integrable (Δ A n k) μ := (integrable_const (2*R)).mono'
      ((hi hAa n k).mono (ℱ.le _)).aestronglyMeasurable
      ((hb n k).mono (fun _ h => by simpa only [Real.norm_eq_abs] using h.2))
    exact predictable_mul_condExp_zero μ ℱ (τ n k) _ _ (hG _) (hm.sub ha)
      ((hZ2 n k).integrable (by norm_num))
      (martingale_quadratic_increment_condExp_zero μ ℱ M A hM hQ hMa _ _ (hτ n (Nat.le_succ k)))
  have hS (n) : MemLp (S n) 2 μ := memLp_finsetSum _ (fun k _ => hZ2 n k)
  apply expected_abs_tendsto_zero_of_sq μ S hS
  have hD (n) : Integrable (e n) μ := by
    apply (integrable_const (2*R)).mono'
      (Measurable.of_eval (fun k : Fin (n+1) => (hAm _).sub (hAm _))).norm.aestronglyMeasurable
    have hh : ∀ᵐ w ∂μ, ∀ k : Fin (n+1), |Δ A n k w| ≤ 2*R :=
      ae_all_iff.2 (fun k => (hb n k).mono (fun _ h => h.2))
    filter_upwards [hh] with w hw
    change ‖e n w‖ ≤ 2*R
    rw [Real.norm_of_nonneg (show 0 ≤ e n w from norm_nonneg _)]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2
      (fun k => by simpa only [Real.norm_eq_abs] using hw k)
  have he := continuous_bounded_expected_max_mesh_increment_tendsto μ A hAm hAc R hR
    (hBound.mono (fun _ h u => (h.2 u).2.1)) s t hst
  have hc := bounded_continuous_martingale_cubic_partitions μ ℱ M hM hMc R hR
    (hBound.mono (fun _ h u => (h.2 u).1)) s t hst
  have hbnd (n) : (∫ w,(S n w)^2 ∂μ) ≤
      2*R^2*((2*R)*(∫ w, ∑ k ∈ Finset.range (n+1), |Δ M n k w|^3 ∂μ) +
        (2*R)*(∫ w,e n w ∂μ)) := by
    have hOrth := conditional_zero_partition_orthogonal μ ℱ (τ n) (hτ n) (Z n) (n+1)
      (fun k _ => hZ2 n k) (fun k _ => hZa n k) (fun k _ => hZz n k)
    rw [show (∫ w,(S n w)^2 ∂μ) = _ from
      integral_sq_sum_of_orthogonal μ (Z n) (n+1) (fun k _ => hZ2 n k) hOrth]
    have hMi (k) : Integrable (fun w => |Δ M n k w|^3) μ := by
      apply (integrable_const ((2*R)^3)).mono'
        ((continuous_abs.measurable.comp ((hi hM.stronglyAdapted n k).mono (ℱ.le _)).measurable).pow_const 3).aestronglyMeasurable
      filter_upwards [hb n k] with w hw
      change ‖|Δ M n k w|^3‖ ≤ _
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) hw.1 _
    calc
      _ = ∫ w, ∑ k ∈ Finset.range (n+1),(Z n k w)^2 ∂μ :=
        (integral_finsetSum _ (fun k _ => (hZ2 n k).integrable_sq)).symm
      _ ≤ ∫ w, 2*R^2*((2*R)*(∑ k ∈ Finset.range (n+1),|Δ M n k w|^3) + (2*R)*e n w) ∂μ := by
        apply integral_mono_ae (integrable_finsetSum _ (fun k _ => (hZ2 n k).integrable_sq))
          ((((integrable_finsetSum _ (fun k _ => hMi k)).const_mul _).add ((hD n).const_mul _)).const_mul _)
        have hCells : ∀ᵐ w ∂μ, ∀ k : ℕ, |Δ M n k w| ≤ 2*R := ae_all_iff.2
          (fun k => (hb n k).mono (fun _ h => h.1))
        filter_upwards [hBound,hCells] with w hw hm
        have hApos (k : ℕ) : 0 ≤ Δ A n k w := sub_nonneg.mpr (hw.1 (hτ n (Nat.le_succ k)))
        have hterm (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
            (Z n k w)^2 ≤ 2*R^2*((2*R)*|Δ M n k w|^3 + e n w * Δ A n k w) := by
          have hGsq := pow_le_pow_left₀ (abs_nonneg _) (hw.2 (τ n k)).2.2 2
          rw [sq_abs] at hGsq
          have hm' : (Δ M n k w)^4 ≤ (2*R)*|Δ M n k w|^3 := by
            calc
              _ = |Δ M n k w|^4 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
              _ ≤ _ := by rw [pow_succ,mul_comm (|Δ M n k w|^3)]; gcongr; exact hm k
          have ha' : Δ A n k w ≤ e n w := by
            have hh := norm_le_pi_norm (fun j : Fin (n+1) => Δ A n j w) ⟨k,Finset.mem_range.mp hk⟩
            exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hh)
          dsimp only [Z]
          rw [mul_pow]
          apply (mul_le_mul_of_nonneg_right hGsq (sq_nonneg _)).trans
          have hsmall : ((Δ M n k w)^2 - Δ A n k w)^2 ≤
              2*((2*R)*|Δ M n k w|^3 + e n w * Δ A n k w) := by
            nlinarith only [hm',mul_le_mul_of_nonneg_right ha' (hApos k),
              sq_nonneg ((Δ M n k w)^2 + Δ A n k w)]
          exact (mul_le_mul_of_nonneg_left hsmall (sq_nonneg R)).trans_eq (by ring)
        refine (Finset.sum_le_sum hterm).trans ?_
        simp only [← Finset.mul_sum,Finset.sum_add_distrib]
        have htotal : (∑ k ∈ Finset.range (n+1),Δ A n k w) ≤ 2*R := by
          rw [Finset.sum_range_sub (fun k => A (τ n k) w)]
          simp only [τ,uniformIntervalSubdivision_end,uniformIntervalSubdivision_zero]
          linarith [le_abs_self (A t w),neg_le_abs (A s w),(hw.2 t).2.1,(hw.2 s).2.1]
        change _ ≤ 2*R^2*((2*R)*(∑ k ∈ Finset.range (n+1),|Δ M n k w|^3) + (2*R)*e n w)
        apply mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
        rw [mul_comm (2*R)]
        exact mul_le_mul_of_nonneg_left htotal (norm_nonneg _)
      _ = _ := by
        rw [integral_const_mul,integral_add
          ((integrable_finsetSum _ (fun k _ => hMi k)).const_mul _) ((hD n).const_mul _),
          integral_const_mul,integral_const_mul]
  exact squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) hbnd
    (by simpa only [mul_zero,add_zero] using ((hc.const_mul (2*R)).add (he.const_mul (2*R))).const_mul (2*R^2))

/-- If the compensators of two martingales have densities q, Gq and
G²q, the increments of the second equal the G-weighted stochastic
sums of the first in the mean-square limit. -/
theorem scaled_martingale_mesh_error
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (M N G : Icc (0 : ℝ) T → Ω → ℝ) (q : ℝ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hM₂ : ∀ t, MemLp (M t) 2 μ) (hN₂ : ∀ t, MemLp (N t) 2 μ)
    (hMa : Martingale (fun t w => (M t w)^2 - ∫ r in Ioc 0 t.val,q r w) ℱ μ)
    (hNa : Martingale (fun t w => (N t w)^2 -
      ∫ r in Ioc 0 t.val,(G (scalarTimeClamp T hT r) w)^2*q r w) ℱ μ)
    (hMN : Martingale (fun t w => M t w*N t w -
      ∫ r in Ioc 0 t.val,G (scalarTimeClamp T hT r) w*q r w) ℱ μ)
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 T))))
    (hG : StronglyAdapted ℱ G)
    (hGm : Measurable (fun w : Icc (0 : ℝ) T × Ω => G w.1 w.2))
    (hGc : ∀ᵐ w ∂μ, Continuous (G · w)) (C : ℝ)
    (hGb : ∀ᵐ w ∂μ, ∀ t, |G t w| ≤ C) (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    let τ := uniformIntervalSubdivision s t hst
    Tendsto (fun n => ∫ w, |(N t w - N s w) - ∑ k ∈ Finset.range (n+1),
      G (τ n k) w*(M (τ n (k+1)) w - M (τ n k) w)| ∂μ) atTop (𝓝 0) := by
  intro τ
  let Δ := fun (X : Icc (0 : ℝ) T → Ω → ℝ) n k w => X (τ n (k+1)) w - X (τ n k) w
  let Z := fun n k w => Δ N n k w - G (τ n k) w*Δ M n k w
  let S := fun n w => ∑ k ∈ Finset.range (n+1),Z n k w
  have hτ (n : ℕ) : Monotone (τ n) := uniformIntervalSubdivision_monotone s t hst n
  have hΔ (X : Icc (0 : ℝ) T → Ω → ℝ) (hX : Martingale X ℱ μ) (n k : ℕ) :
      StronglyMeasurable[ℱ (τ n (k+1))] (Δ X n k) :=
    (hX.stronglyAdapted _).sub ((hX.stronglyAdapted _).mono (ℱ.mono (hτ n (Nat.le_succ k))))
  have hp (n k) : MemLp (fun w => G (τ n k) w*Δ M n k w) 2 μ := by
    have hd : MemLp (Δ M n k) 2 μ := (hM₂ _).sub (hM₂ _)
    refine (hd.norm.const_mul C).mono'
      (((hG _).mono (ℱ.le _)).aestronglyMeasurable.mul hd.aestronglyMeasurable) ?_
    filter_upwards [hGb] with w hw
    simp only [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hw _) (abs_nonneg _)
  have hZ₂ (n k) : MemLp (Z n k) 2 μ := ((hN₂ _).sub (hN₂ _)).sub (hp n k)
  have hZa (n k) : StronglyMeasurable[ℱ (τ n (k+1))] (Z n k) :=
    (hΔ N hN n k).sub (((hG _).mono (ℱ.mono (hτ n (Nat.le_succ k)))).mul (hΔ M hM n k))
  have hz (n k) : condExp (ℱ (τ n k)) μ (Z n k) =ᵐ[μ] 0 := by
    have ha := martingale_increment_condExp_zero μ ℱ N hN _ _ (hτ n (Nat.le_succ k))
    have hb := predictable_mul_condExp_zero μ ℱ (τ n k) _ _ (hG _)
      (((hM₂ _).sub (hM₂ _)).integrable (by norm_num)) ((hp n k).integrable (by norm_num))
      (martingale_increment_condExp_zero μ ℱ M hM _ _ (hτ n (Nat.le_succ k)))
    filter_upwards [condExp_sub (((hN₂ _).sub (hN₂ _)).integrable (by norm_num))
      ((hp n k).integrable (by norm_num)) (ℱ (τ n k)),ha,hb] with w h ha hb
    change condExp (ℱ (τ n k)) μ (Δ N n k) w = 0 at ha
    change condExp (ℱ (τ n k)) μ (fun w => G (τ n k) w*Δ M n k w) w = 0 at hb
    apply h.trans
    change condExp (ℱ (τ n k)) μ (Δ N n k) w -
      condExp (ℱ (τ n k)) μ (fun w => G (τ n k) w*Δ M n k w) w = 0
    rw [ha,hb,sub_self]
  have he (n w) : S n w = (N t w - N s w) - ∑ k ∈ Finset.range (n+1), G (τ n k) w*Δ M n k w := by
    simp only [S,Z,Finset.sum_sub_distrib]
    rw [show (∑ k ∈ Finset.range (n+1), Δ N n k w) = N t w-N s w by
      rw [Finset.sum_range_sub (fun k => N (τ n k) w)]
      simp only [τ,uniformIntervalSubdivision_end,uniformIntervalSubdivision_zero]]
  change Tendsto (fun n => ∫ w, |(N t w - N s w) - ∑ k ∈ Finset.range (n+1),
    G (τ n k) w*Δ M n k w| ∂μ) atTop (𝓝 0)
  simp_rw [← he]
  apply expected_abs_tendsto_zero_of_sq μ S (fun n => memLp_finsetSum _ (fun k _ => hZ₂ n k))
  let g (w : Ω × ℝ) := G (scalarTimeClamp T hT w.2) w.1
  let ν := μ.prod (volume.restrict (Ioc 0 T))
  have hgm : Measurable g := hGm.comp (((scalarTimeClamp T hT).measurable.comp measurable_snd).prodMk measurable_fst)
  have hgi (p : ℕ) : Integrable (fun w : Ω × ℝ => g w ^ p * q w.2 w.1) ν := by
    apply hqi.bdd_mul (hgm.pow_const p).aestronglyMeasurable (c := C^p)
    have he : ∀ᵐ w : Ω × ℝ ∂ν, ∀ t, |G t w.1| ≤ C := Measure.quasiMeasurePreserving_fst.ae hGb
    filter_upwards [he] with w hw
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw _) _
  have hA := martingale_pair_expected_mixed_density hT μ ℱ N N (fun r w => (G (scalarTimeClamp T hT r) w)^2*q r w)
    hN hN (by simpa only [pow_two] using hNa) hN₂ hN₂ ((hgm.pow_const 2).mul hqm) (hgi 2)
    s t hst (fun _ _ => 1) (fun _ => stronglyMeasurable_const) measurable_const
    (ae_of_all _ (fun _ => continuous_const)) 1 (ae_of_all _ (fun _ _ => by norm_num))
  have hB := martingale_pair_expected_mixed_density hT μ ℱ M N (fun r w => G (scalarTimeClamp T hT r) w*q r w)
    hM hN hMN hM₂ hN₂ (hgm.mul hqm) (by simpa only [pow_one] using hgi 1)
    s t hst G hG hGm hGc C (hGb.mono (fun _ h u => by simpa only [Real.norm_eq_abs] using h u))
  have hD := martingale_pair_expected_mixed_density hT μ ℱ M M q
    hM hM (by simpa only [pow_two] using hMa) hM₂ hM₂ hqm hqi s t hst (fun u w => (G u w)^2)
    (fun u => (hG u).pow 2) (hGm.pow_const 2) (hGc.mono (fun _ h => h.pow 2)) (C^2)
    (hGb.mono (fun w h u => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h u) 2))
  let α := ∫ w : Ω × ℝ,g w^2*q w.2 w.1 ∂μ.prod (volume.restrict (Ioc s.val t.val))
  change Tendsto _ _ (𝓝 α) at hD
  have hA' : Tendsto (fun n => ∫ w,∑ k ∈ Finset.range (n+1),(Δ N n k w)^2 ∂μ) atTop (𝓝 α) := by
    simpa only [one_mul,pow_two,α,g,Δ,τ] using hA
  have hB' : Tendsto (fun n => ∫ w,∑ k ∈ Finset.range (n+1),
      G (τ n k) w*(Δ M n k w*Δ N n k w) ∂μ) atTop (𝓝 α) := by
    simpa only [α,g,Δ,τ,pow_two,mul_assoc] using hB
  have hD' : Tendsto (fun n => ∫ w,∑ k ∈ Finset.range (n+1),
      (G (τ n k) w*Δ M n k w)^2 ∂μ) atTop (𝓝 α) := by
    apply hD.congr'
    exact Eventually.of_forall (fun n => integral_congr_ae (ae_of_all _ (fun w =>
      Finset.sum_congr rfl (fun k _ => by dsimp only [Δ,τ]; ring))))
  have hlim := (hA'.sub (hB'.const_mul 2)).add hD'
  have hsum (n) : (∫ w,(S n w)^2 ∂μ) =
      (∫ w,∑ k ∈ Finset.range (n+1),(Δ N n k w)^2 ∂μ) -
      2*(∫ w,∑ k ∈ Finset.range (n+1),G (τ n k) w*(Δ M n k w*Δ N n k w) ∂μ) +
      (∫ w,∑ k ∈ Finset.range (n+1),(G (τ n k) w*Δ M n k w)^2 ∂μ) := by
    have ho := conditional_zero_partition_orthogonal μ ℱ (τ n) (hτ n) (Z n) (n+1)
      (fun k _ => hZ₂ n k) (fun k _ => hZa n k) (fun k _ => hz n k)
    rw [show (∫ w,(S n w)^2 ∂μ) = _ from
      integral_sq_sum_of_orthogonal μ (Z n) (n+1) (fun k _ => hZ₂ n k) ho]
    have ha (k : ℕ) : Integrable (fun w => (Δ N n k w)^2) μ := ((hN₂ _).sub (hN₂ _)).integrable_sq
    have hb (k : ℕ) : Integrable (fun w => G (τ n k) w*(Δ M n k w*Δ N n k w)) μ := by
      have hn : MemLp (Δ N n k) 2 μ := (hN₂ _).sub (hN₂ _)
      convert (hp n k).integrable_mul hn using 1
      funext w
      exact (mul_assoc ..).symm
    have hd (k : ℕ) : Integrable (fun w => (G (τ n k) w*Δ M n k w)^2) μ := (hp n k).integrable_sq
    simp_rw [integral_finsetSum _ (fun k _ => ha k),integral_finsetSum _ (fun k _ => hb k),
      integral_finsetSum _ (fun k _ => hd k),Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [show (fun w => (Z n k w)^2) = fun w => (Δ N n k w)^2 -
      2*(G (τ n k) w*(Δ M n k w*Δ N n k w)) + (G (τ n k) w*Δ M n k w)^2 by
        funext w; dsimp only [Z]; ring]
    have htwo : Integrable (fun w => 2*(G (τ n k) w*(Δ M n k w*Δ N n k w))) μ := (hb k).const_mul 2
    have hadd := integral_add ((ha k).sub htwo) (hd k)
    have hsub := integral_sub (ha k) htwo
    simp only [Pi.sub_apply] at hadd hsub
    rw [hadd,hsub,integral_const_mul]
  simp_rw [hsum]
  simpa only [show α-2*α+α=0 by ring] using hlim

end LSV
