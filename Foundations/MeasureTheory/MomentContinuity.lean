/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DyadicContinuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! A continuous modification on a compact time interval from fourth moment estimates. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {T C : ℝ}

private theorem fourthMoment_grid_bound {U V : Ω → E} (hU : Measurable U) (hV : Measurable V)
    {r b : ℝ} (hr : 0 < r)
    (h : (∫⁻ ω, ENNReal.ofReal (dist (U ω) (V ω) ^ 4) ∂P) ≤ ENNReal.ofReal b) :
    P {ω | r < dist (U ω) (V ω)} ≤ ENNReal.ofReal (b / r^4) := by
  let F (ω : Ω) := ENNReal.ofReal (dist (U ω) (V ω) ^ 4)
  have hF : Measurable F := ((hU.dist hV).pow_const (4 : ℕ)).ennreal_ofReal
  have hpos : 0 < r^4 := pow_pos hr _
  rw [ENNReal.ofReal_div_of_pos hpos]
  calc
    _ ≤ P {ω | ENNReal.ofReal (r^4) ≤ F ω} :=
      measure_mono fun ω hω => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le
        (le_of_lt (show r < dist (U ω) (V ω) from hω)) _)
    _ ≤ (∫⁻ ω, F ω ∂P) / ENNReal.ofReal (r^4) :=
      meas_ge_le_lintegral_div hF.aemeasurable (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
    _ ≤ _ := ENNReal.div_le_div_right h _

private theorem fourthMoment_geometric (T C r : ℝ) (n : ℕ) :
    (2 : ℝ)^n * (C * (T / (2 : ℝ)^n)^2 / (r^n)^4) =
      C * T^2 * (2 / ((2 : ℝ)^2 * r^4))^n := by
  rw [div_pow,pow_right_comm (2 : ℝ) n 2,pow_right_comm r n 4,div_pow,mul_pow]
  ring

/-- Borel–Cantelli bound for at most 2^n pairs of dates at distance at
most one mesh length. The dates may repeat. -/
private theorem ae_fourthMoment_grid (X : ℝ → Ω → E)
    (hm : ∀ t ∈ Icc 0 T, Measurable (X t)) (hC : 0 ≤ C)
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      (∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X t ω) ^ 4) ∂P) ≤ ENNReal.ofReal (C * (t-s)^2))
    (s t : ℕ → ℕ → ℝ)
    (hst : ∀ n k : ℕ, k < 2^n → s n k ∈ Icc 0 T ∧ t n k ∈ Icc 0 T ∧
      0 ≤ t n k - s n k ∧ t n k - s n k ≤ T / (2 : ℝ)^n) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k < 2^n →
      dist (X (s n k) ω) (X (t n k) ω) ≤ (9 / 10 : ℝ)^n := by
  let r : ℝ := 9/10
  let q := 2 / ((2 : ℝ)^2 * r^4)
  let A (n k : ℕ) := {ω | r^n < dist (X (s n k) ω) (X (t n k) ω)}
  let B (n : ℕ) := ⋃ k ∈ Finset.range (2^n), A n k
  have hA (n k : ℕ) (hk : k < 2^n) :
      P (A n k) ≤ ENNReal.ofReal (C * (T / (2 : ℝ)^n)^2 / (r^n)^4) := by
    obtain ⟨hs,ht,h₀,h₁⟩ := hst n k hk
    apply fourthMoment_grid_bound (hm _ hs) (hm _ ht) (pow_pos (by norm_num : 0 < r) n)
    exact (h _ hs _ ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2) hC))
  have hB (n : ℕ) : P (B n) ≤ ENNReal.ofReal (C * T^2 * q^n) := by
    let b := C * (T / (2 : ℝ)^n)^2 / (r^n)^4
    calc
      _ ≤ ∑ k ∈ Finset.range (2^n), P (A n k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (2^n), ENNReal.ofReal b :=
        Finset.sum_le_sum fun k hk => hA n k (Finset.mem_range.mp hk)
      _ = ENNReal.ofReal ((2 : ℝ)^n * b) := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity)]
        norm_cast
      _ = _ := congrArg ENNReal.ofReal (fourthMoment_geometric T C r n)
  have hsum : Summable (fun n : ℕ => C * T^2 * q^n) := by
    have hq : 0 ≤ q ∧ q < 1 := by norm_num [q,r]
    exact (summable_geometric_of_lt_one hq.1 hq.2).mul_left _
  have hfin : (∑' n, P (B n)) < ∞ :=
    (ENNReal.tsum_le_tsum hB).trans_lt hsum.tsum_ofReal_lt_top
  filter_upwards [ae_eventually_notMem hfin.ne] with ω hω
  filter_upwards [hω] with n hn k hk
  exact le_of_not_gt fun hgt => hn (mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,hgt⟩)

private theorem fourthMoment_grid_endpoints (hT : 0 < T) (n k : ℕ) (hk : k < 2^n) :
    let a := T * (k : ℝ) / (2 : ℝ)^n
    let b := T * ((k : ℝ)+1) / (2 : ℝ)^n
    a ∈ Icc 0 T ∧ b ∈ Icc 0 T ∧ 0 ≤ b-a ∧ b-a ≤ T / (2 : ℝ)^n := by
  intro a b
  have he : b-a = T / (2 : ℝ)^n := by unfold a b; ring
  have h₀ : 0 ≤ b-a := he.symm ▸ (by positivity : 0 ≤ T / (2 : ℝ)^n)
  have h₁ : b ≤ T := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).mpr
    apply mul_le_mul_of_nonneg_left _ hT.le
    exact_mod_cast (show k+1 ≤ 2^n from hk)
  exact ⟨⟨by unfold a; positivity,(sub_nonneg.mp h₀).trans h₁⟩,
    ⟨by unfold b; positivity,h₁⟩,h₀,he.le⟩

private noncomputable def momentDyadicLeft (T t : ℝ) (n : ℕ) : ℝ :=
  T * (⌊t*(2 : ℝ)^n/T⌋₊ : ℝ) / (2 : ℝ)^n

private theorem momentDyadicLeft_spec (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) :
    momentDyadicLeft T t n ∈ Icc 0 T ∧ 0 ≤ t - momentDyadicLeft T t n ∧
      t - momentDyadicLeft T t n ≤ T / (2 : ℝ)^n := by
  let x := t * (2 : ℝ)^n / T
  have hp : 0 < (2 : ℝ)^n := by positivity
  have hx : 0 ≤ x := div_nonneg (mul_nonneg ht.1 hp.le) hT.le
  have h₁ : momentDyadicLeft T t n ≤ t :=
    (div_le_iff₀ hp).mpr ((le_div_iff₀' hT).mp (Nat.floor_le hx))
  have h₂ : t < momentDyadicLeft T t n + T / (2 : ℝ)^n := by
    unfold momentDyadicLeft
    rw [← add_div,lt_div_iff₀ hp]
    simpa only [mul_add,mul_one] using (div_lt_iff₀' hT).mp (Nat.lt_floor_add_one x)
  exact ⟨⟨by unfold momentDyadicLeft; positivity,h₁.trans ht.2⟩,sub_nonneg.mpr h₁,
    (sub_le_iff_le_add'.mpr h₂.le)⟩

/-- At each fixed date, the left approximation converges to the given
random variable outside a null set which may depend on the date. -/
private theorem ae_tendsto_momentDyadicLeft (hT : 0 < T) (X : ℝ → Ω → E)
    (hm : ∀ t ∈ Icc 0 T, Measurable (X t)) (hC : 0 ≤ C)
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      (∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X t ω) ^ 4) ∂P) ≤ ENNReal.ofReal (C * (t-s)^2))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X (momentDyadicLeft T t n) ω) atTop (𝓝 (X t ω)) := by
  have hgrid := ae_fourthMoment_grid X hm hC h (fun n _ => momentDyadicLeft T t n)
    (fun _ _ => t) (fun n _ _ => ⟨(momentDyadicLeft_spec hT ht n).1,ht,
      (momentDyadicLeft_spec hT ht n).2⟩)
  filter_upwards [hgrid] with ω hω
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9/10) (by norm_num))
  exact hω.mono fun n hn => hn 0 (by positivity)

/-- A fourth moment bound quadratic in elapsed time gives a measurable
modification with continuous paths on the closed interval. Equality with
the given process holds almost everywhere separately at each fixed date. -/
theorem exists_continuous_modification_of_fourthMoment [CompleteSpace E]
    (hT : 0 < T) (X : ℝ → Ω → E) (hm : ∀ t ∈ Icc 0 T, Measurable (X t))
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      (∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X t ω) ^ 4) ∂P) ≤ ENNReal.ofReal (C * (t-s)^2)) :
    ∃ Y : ℝ → Ω → E, (∀ ω, ContinuousOn (fun t => Y t ω) (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, Measurable (Y t) ∧ Y t =ᵐ[P] X t := by
  classical
  have hgrid := ae_fourthMoment_grid X hm hC h (fun n k => T*(k : ℝ)/(2 : ℝ)^n)
    (fun n k => T*((k : ℝ)+1)/(2 : ℝ)^n) (fourthMoment_grid_endpoints hT)
  obtain ⟨N,hsub,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hgrid)
  let U (t : ℝ) (ω : Ω) := if ω ∈ N then X 0 ω else X t ω
  have hU (t : ℝ) (ht : t ∈ Icc 0 T) : Measurable (U t) :=
    Measurable.ite hN (hm 0 (left_mem_Icc.mpr hT.le)) (hm t ht)
  have hevery (ω : Ω) : ∃ g : ℝ → E, ContinuousOn g (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, Tendsto (fun n => U (momentDyadicLeft T t n) ω) atTop (𝓝 (g t)) := by
    apply DufetelleMath.Analysis.exists_continuousOn_of_dyadic_increments hT
      (fun t => U t ω) (fun n => (9/10 : ℝ)^n) (fun n => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    by_cases hω : ω ∈ N
    · exact Eventually.of_forall fun n k _ => by
        simp only [U,ite_eq_left hω,dist_self]
        positivity
    · simp only [U,ite_eq_right hω]
      exact not_not.mp fun hbad => hω (hsub hbad)
  let Y (t : ℝ) (ω : Ω) := (hevery ω).choose t
  refine ⟨Y,fun ω => (hevery ω).choose_spec.1,fun t ht => ⟨?_,?_⟩⟩
  · apply measurable_of_tendsto_metrizable (f := fun n => U (momentDyadicLeft T t n))
    · exact fun n => hU _ (momentDyadicLeft_spec hT ht n).1
    · exact tendsto_pi_nhds.mpr fun ω => (hevery ω).choose_spec.2 t ht
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull,
      ae_tendsto_momentDyadicLeft hT X hm hC h t ht] with ω hω hx
    have hy := (hevery ω).choose_spec.2 t ht
    simp only [U,ite_eq_right hω] at hy
    exact tendsto_nhds_unique hy hx

end DufetelleMath.MeasureTheory
