/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarMaximumExpectedTaylor
import LSV.StrongExistence.SemimartingaleExpectedLinear

/-! The expected Itô identity of a tested smooth maximum on bounded
continuous pairs, using the common-noise cross compensator. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000

namespace LSV

/-- Bounded local data for one scalar coordinate of the calculation. -/
structure BoundedScalarItoData {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    (μ : Measure Ω) (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (R L : ℝ) where
  state : Icc (0 : ℝ) T → Ω → ℝ
  mart : Icc (0 : ℝ) T → Ω → ℝ
  drift : ℝ → Ω → ℝ
  diff : ℝ → Ω → ℝ
  adapted : StronglyAdapted ℱ state
  measurable_state : Measurable (fun z : Icc (0 : ℝ) T × Ω => state z.1 z.2)
  continuous_state : ∀ᵐ ξ ∂μ, Continuous (state · ξ)
  continuous_mart : ∀ᵐ ξ ∂μ, Continuous (mart · ξ)
  is_mart : Martingale mart ℱ μ
  bound : ∀ᵐ ξ ∂μ, ∀ t, |state t ξ| ≤ R ∧ |mart t ξ| ≤ R
  drift_increments : ∀ᵐ ξ ∂μ, ∀ u v, state v ξ-state u ξ =
    mart v ξ-mart u ξ + ((∫ r in Ioc 0 v.val, drift r ξ) - ∫ r in Ioc 0 u.val, drift r ξ)
  drift_variation : ∀ᵐ ξ ∂μ, ∀ u v, u ≤ v →
    |(state v ξ-state u ξ)-(mart v ξ-mart u ξ)| ≤ L*(v.val-u.val)
  measurable_drift : Measurable (fun z : Ω × ℝ => drift z.2 z.1)
  measurable_diff : Measurable (fun z : Ω × ℝ => diff z.2 z.1)
  integrable_drift : Integrable (fun z : Ω × ℝ => drift z.2 z.1)
    (μ.prod (volume.restrict (Ioc 0 T)))
  square_diff : MemLp (fun z : Ω × ℝ => diff z.2 z.1) 2
    (μ.prod (volume.restrict (Ioc 0 T)))
  compensator : Martingale (fun t ξ => (mart t ξ)^2 - ∫ r in Ioc 0 t.val, (diff r ξ)^2) ℱ μ

/-- The expected test identity for the maximum smoothed at scale
(\varepsilon), with the exact bracket density of the pair. -/
theorem smoothScalarMaximum_expected_ito_bounded_pair
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (X Y : BoundedScalarItoData μ ℱ R L)
    (cross : Martingale (fun t ξ => X.mart t ξ*Y.mart t ξ -
      ∫ r in Ioc 0 t.val, X.diff r ξ*Y.diff r ξ) ℱ μ)
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (ε : ℝ) (hε : 0 < ε) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    let M := fun u ξ => smoothScalarMaximum ε (X.state u ξ) (Y.state u ξ)
    let W := fun u ξ => smoothScalarMaximumWeight ε (X.state u ξ) (Y.state u ξ)
    let u := fun z : Ω × ℝ => scalarTimeClamp T hT z.2
    let B := fun z : Ω × ℝ => W (u z) z.1*X.drift z.2 z.1 + (1-W (u z) z.1)*Y.drift z.2 z.1
    let D := fun z : Ω × ℝ => W (u z) z.1*X.diff z.2 z.1 + (1-W (u z) z.1)*Y.diff z.2 z.1
    (∫ ξ, φ (M t ξ) ∂μ) - (∫ ξ, φ (M s ξ) ∂μ) =
      ∫ z : Ω × ℝ, deriv φ (M (u z) z.1)*
        (B z + deriv (deriv (smoothAbsolute ε)) (X.state (u z) z.1-Y.state (u z) z.1)*
          (X.diff z.2 z.1-Y.diff z.2 z.1)^2/4) +
        deriv (deriv φ) (M (u z) z.1)*(D z)^2/2 ∂μ.prod (volume.restrict (Ioc s.val t.val)) := by
  intro M W u B D
  let τ := uniformIntervalSubdivision s t hst
  let Δ := fun (Z : Icc (0 : ℝ) T → Ω → ℝ) n k ξ => Z (τ n (k+1)) ξ-Z (τ n k) ξ
  let ν := μ.prod (volume.restrict (Ioc s.val t.val))
  let p := fun z : ℝ × ℝ => smoothScalarMaximum ε z.1 z.2
  let w := fun z : ℝ × ℝ => smoothScalarMaximumWeight ε z.1 z.2
  let l := fun z => deriv φ (p z)
  let a := fun z : ℝ × ℝ => l z*deriv (deriv (smoothAbsolute ε)) (z.1-z.2)/4
  let b := fun z => deriv (deriv φ) (p z)/2
  let G := fun (g : ℝ × ℝ → ℝ) u ξ => g (X.state u ξ,Y.state u ξ)
  let F : Fin 5 → ℝ × ℝ → ℝ := ![fun z => l z*w z,fun z => l z*(1-w z),
    fun z => a z+b z*(w z)^2,fun z => -2*a z+2*b z*w z*(1-w z),
    fun z => a z+b z*(1-w z)^2]
  let q : Fin 5 → ℝ → Ω → ℝ := ![X.drift,Y.drift,fun r ξ => (X.diff r ξ)^2,
    fun r ξ => X.diff r ξ*Y.diff r ξ,fun r ξ => (Y.diff r ξ)^2]
  let I := fun i z => G (F i) (u z) z.1*q i z.2 z.1
  let K : Fin 5 → ℕ → ℕ → Ω → ℝ :=
    ![Δ X.state,Δ Y.state,fun n k ξ => (Δ X.state n k ξ)^2,
      fun n k ξ => Δ X.state n k ξ*Δ Y.state n k ξ,fun n k ξ => (Δ Y.state n k ξ)^2]
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ₁ : ContDiff ℝ 1 (deriv φ) := ContDiff.deriv' (n := 1) hφ₂
  have ha₁ : ContDiff ℝ 1 (deriv (smoothAbsolute ε)) :=
    ContDiff.deriv' (n := 1) (smoothAbsolute_contDiff ε hε)
  have hp : Continuous p := by
    have hs := (smoothAbsolute_contDiff ε hε).continuous
    dsimp only [p,smoothScalarMaximum]
    fun_prop
  have hw : Continuous w := by
    have hs := ha₁.continuous
    dsimp only [w,smoothScalarMaximumWeight]
    fun_prop
  have hl : Continuous l := hφ₁.continuous.comp hp
  have ha : Continuous a :=
    (hl.mul ((ha₁.continuous_deriv (by norm_num)).comp (continuous_fst.sub continuous_snd))).div_const _
  have hb : Continuous b := ((hφ₁.continuous_deriv (by norm_num)).comp hp).div_const _
  have hF (i : Fin 5) : Continuous (F i) := by
    fin_cases i
    · exact hl.mul hw
    · exact hl.mul (continuous_const.sub hw)
    · exact ha.add (hb.mul (hw.pow 2))
    · exact ((continuous_const (y := (-2 : ℝ))).mul ha).add
        ((((continuous_const (y := (2 : ℝ))).mul hb).mul hw).mul (continuous_const.sub hw))
    · exact ha.add (hb.mul ((continuous_const.sub hw).pow 2))
  have hStateZ : ∀ᵐ ξ ∂μ, ∀ t, |X.state t ξ| ≤ R ∧ |Y.state t ξ| ≤ R := by
    filter_upwards [X.bound,Y.bound] with ξ hx hy t
    exact ⟨(hx t).1,(hy t).1⟩
  have hG (i : Fin 5) : StronglyAdapted ℱ (G (F i)) :=
    fun u => (hF i).comp_stronglyMeasurable ((X.adapted u).prodMk (Y.adapted u))
  have hGm (i : Fin 5) : Measurable (fun z : Icc (0 : ℝ) T × Ω => G (F i) z.1 z.2) :=
    (hF i).measurable.comp (X.measurable_state.prodMk Y.measurable_state)
  have hGc (i : Fin 5) : ∀ᵐ ξ ∂μ, Continuous (G (F i) · ξ) := by
    filter_upwards [X.continuous_state,Y.continuous_state] with ξ hx hy
    exact (hF i).comp (hx.prodMk hy)
  have hGbound (i : Fin 5) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ξ ∂μ, ∀ u, ‖G (F i) u ξ‖ ≤ C := by
    obtain ⟨C,hC⟩ := ((isCompact_Icc.prod isCompact_Icc).image (hF i)).isBounded.exists_norm_le
    exact ⟨max C 0,le_max_right _ _,hStateZ.mono (fun ξ hξ u =>
      (hC _ ⟨_,⟨abs_le.mp (hξ u).1,abs_le.mp (hξ u).2⟩,rfl⟩).trans (le_max_left _ _))⟩
  have hXm (g : BoundedScalarItoData μ ℱ R L) (u : Icc (0 : ℝ) T) : Measurable (g.state u) :=
    g.measurable_state.comp (measurable_const.prodMk measurable_id)
  have hQ (g h : BoundedScalarItoData μ ℱ R L) (i : Fin 5)
      (hq : q i = fun r ξ => g.diff r ξ*h.diff r ξ)
      (hK : K i = fun n k ξ => Δ g.state n k ξ*Δ h.state n k ξ)
      (hc : Martingale (fun t ξ => g.mart t ξ*h.mart t ξ -
        ∫ r in Ioc 0 t.val, g.diff r ξ*h.diff r ξ) ℱ μ) :
      Tendsto (fun n => ∫ ξ, ∑ k ∈ Finset.range (n+1), G (F i) (τ n k) ξ*K i n k ξ ∂μ)
        atTop (𝓝 (∫ z, I i z ∂ν)) := by
    obtain ⟨C,hC₀,hC⟩ := hGbound i
    have hB : ∀ᵐ ξ ∂μ, ∀ t, |g.state t ξ| ≤ R ∧ |h.state t ξ| ≤ R ∧
        |g.mart t ξ| ≤ R ∧ |h.mart t ξ| ≤ R := by
      filter_upwards [g.bound,h.bound] with ξ hg hh t
      exact ⟨(hg t).1,(hh t).1,(hg t).2,(hh t).2⟩
    rw [hK]
    have hI : I i = fun z => G (F i) (u z) z.1*(g.diff z.2 z.1*h.diff z.2 z.1) := by
      funext z
      simp only [I,hq]
    rw [hI]
    exact semimartingale_pair_expected_mixed_density hT μ ℱ g.state h.state g.mart h.mart
      (hXm g) (hXm h) h.continuous_state g.continuous_mart g.is_mart h.is_mart R L hR hL hB
      (by filter_upwards [g.drift_variation,h.drift_variation] with ξ hg hh u v huv
          exact ⟨hg u v huv,hh u v huv⟩)
      _ hc (g.measurable_diff.mul h.measurable_diff) (g.square_diff.integrable_mul h.square_diff)
      s t hst _ (hG i) (hGm i) (hGc i) C hC₀ hC
  have hD (g : BoundedScalarItoData μ ℱ R L) (i : Fin 5) (hq : q i = g.drift) (hK : K i = Δ g.state) :
      Tendsto (fun n => ∫ ξ, ∑ k ∈ Finset.range (n+1), G (F i) (τ n k) ξ*K i n k ξ ∂μ)
        atTop (𝓝 (∫ z, I i z ∂ν)) := by
    obtain ⟨C,_,hC⟩ := hGbound i
    rw [hK]
    have hI : I i = fun z => G (F i) (u z) z.1*g.drift z.2 z.1 := by
      funext z
      simp only [I,hq]
    rw [hI]
    exact semimartingale_expected_linear_density hT μ ℱ g.state g.mart g.is_mart g.drift
      g.measurable_drift g.integrable_drift g.drift_increments s t hst _
      (hG i) (hGm i) (hGc i) C hC
  have h00 (g : BoundedScalarItoData μ ℱ R L) :
      Martingale (fun t ξ => g.mart t ξ*g.mart t ξ -
        ∫ r in Ioc 0 t.val, g.diff r ξ*g.diff r ξ) ℱ μ :=
    by simpa only [pow_two] using g.compensator
  have hlim (i : Fin 5) :
      Tendsto (fun n => ∫ ξ, ∑ k ∈ Finset.range (n+1), G (F i) (τ n k) ξ*K i n k ξ ∂μ)
        atTop (𝓝 (∫ z, I i z ∂ν)) := by
    fin_cases i
    · exact hD X 0 rfl rfl
    · exact hD Y 1 rfl rfl
    · exact hQ X X 2 (by simp [q,pow_two,Matrix.cons_val_zero,Matrix.cons_val_succ])
        (by simp [K,pow_two,Matrix.cons_val_zero,Matrix.cons_val_succ]) (h00 X)
    · exact hQ X Y 3 rfl rfl cross
    · exact hQ Y Y 4 (by simp [q,pow_two,Matrix.cons_val_zero,Matrix.cons_val_succ])
        (by simp [K,pow_two,Matrix.cons_val_zero,Matrix.cons_val_succ]) (h00 Y)
  have hCalc := tendsto_finsetSum Finset.univ (fun i _ => hlim i)
  have hCube (g : BoundedScalarItoData μ ℱ R L) :
      Tendsto (fun n => ∫ ξ, ∑ k ∈ Finset.range (n+1), |Δ g.state n k ξ|^3 ∂μ) atTop (𝓝 0) :=
    semimartingale_expected_cubic_mesh_tendsto μ ℱ g.state g.mart (hXm g) g.is_mart
      g.continuous_mart R L hR hL g.bound g.drift_variation s t hst
  have hMax := smoothScalarMaximum_expected_taylor_sums μ X.state Y.state (hXm X) (hXm Y)
    R hR hStateZ s t hst ε hε φ hφ
    (sum_abs_cubic_mesh_tendsto μ X.state Y.state (hXm X) (hXm Y) R hR hStateZ s t hst
      (hCube X) (hCube Y))
  have hSum (n : ℕ) (i : Fin 5) (k : ℕ) :
      Integrable (fun ξ => G (F i) (τ n k) ξ*K i n k ξ) μ := by
    obtain ⟨C,hC₀,hC⟩ := hGbound i
    let g := fun Z ξ => Δ Z n k ξ
    have hi (Z : BoundedScalarItoData μ ℱ R L) : MemLp (g Z.state) 2 μ := by
      apply MemLp.of_bound ((hXm Z _).sub (hXm Z _)).aestronglyMeasurable (2*R)
      filter_upwards [Z.bound] with ξ hz
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [(hz (τ n (k+1))).1,(hz (τ n k)).1])
    have hKi : Integrable (K i n k) μ := by
      fin_cases i
      · exact (hi X).integrable (by norm_num)
      · exact (hi Y).integrable (by norm_num)
      · exact (hi X).integrable_sq
      · exact (hi X).integrable_mul (hi Y)
      · exact (hi Y).integrable_sq
    exact hKi.bdd_mul ((hG i _).mono (ℱ.le _)).aestronglyMeasurable (hC.mono (fun _ hz => hz _))
  have hQi (i : Fin 5) : Integrable (fun z : Ω × ℝ => q i z.2 z.1)
      (μ.prod (volume.restrict (Ioc 0 T))) := by
    fin_cases i
    · exact X.integrable_drift
    · exact Y.integrable_drift
    · exact X.square_diff.integrable_sq
    · exact X.square_diff.integrable_mul Y.square_diff
    · exact Y.square_diff.integrable_sq
  have hIi (i : Fin 5) : Integrable (I i) ν := by
    obtain ⟨C,hC₀,hC⟩ := hGbound i
    have hm : Measurable (fun z : Ω × ℝ => G (F i) (u z) z.1) :=
      (hGm i).comp (((scalarTimeClamp T hT).continuous.measurable.comp measurable_snd).prodMk measurable_fst)
    apply ((hQi i).mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (Ioc_subset_Ioc s.2.1 t.2.2) le_rfl))).bdd_mul hm.aestronglyMeasurable
    exact (Measure.quasiMeasurePreserving_fst.ae hC).mono (fun z hz => hz _)
  have hN (n : ℕ) : (∑ i : Fin 5, ∫ ξ, ∑ k ∈ Finset.range (n+1),
      G (F i) (τ n k) ξ*K i n k ξ ∂μ) =
      ∫ ξ, ∑ k ∈ Finset.range (n+1),
        (deriv φ (M (τ n k) ξ)*(W (τ n k) ξ*Δ X.state n k ξ +
          (1-W (τ n k) ξ)*Δ Y.state n k ξ) +
          (deriv φ (M (τ n k) ξ)*deriv (deriv (smoothAbsolute ε))
            (X.state (τ n k) ξ-Y.state (τ n k) ξ)*(Δ X.state n k ξ-Δ Y.state n k ξ)^2/4 +
          deriv (deriv φ) (M (τ n k) ξ)*(W (τ n k) ξ*Δ X.state n k ξ+
            (1-W (τ n k) ξ)*Δ Y.state n k ξ)^2/2)) ∂μ := by
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hSum n i k))]
    apply integral_congr_ae
    apply ae_of_all
    intro ξ
    change (∑ i : Fin 5, ∑ k ∈ Finset.range (n+1), G (F i) (τ n k) ξ*K i n k ξ) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,add_zero,F,K,G,
      Matrix.cons_val_zero,Matrix.cons_val_succ,p,w,l,a,b,M,W]
    ring
  have hLimit := tendsto_nhds_unique hMax (hCalc.congr' (Eventually.of_forall hN))
  rw [hLimit,← integral_finsetSum _ (fun i _ => hIi i)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,add_zero,F,q,I,G,
    Matrix.cons_val_zero,Matrix.cons_val_succ,p,w,l,a,b,M,W,B,D]
  ring

end LSV
