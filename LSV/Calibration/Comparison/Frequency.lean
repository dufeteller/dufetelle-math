/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing conditional laws through their characteristic functions

Only the last energy inequality is an input from the evolution equation.
The Fourier representation below describes multiplication of both laws
by the same finite trigonometric polynomial, followed by normalization.
-/

open MeasureTheory
namespace LSV.Calibration.Comparison.Frequency
noncomputable section
set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

def gap (μ ν : Measure ℝ) (k : ℝ) := ‖charFun μ k - charFun ν k‖

def error (μ ν P Q : Measure ℝ) (k : ℝ) :=
  ‖(charFun P k - charFun Q k) - (charFun μ k - charFun ν k)‖

theorem gap_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : ℝ) : gap μ ν k ≤ 2 :=
  (norm_sub_le _ _).trans (by linarith [norm_charFun_le_one (μ := μ) k, norm_charFun_le_one (μ := ν) k])

/-- Fourier form of the normalized tilt with a common constant mode one. -/
def Tilt (ω : ι → ℝ) (c : ι → ℂ) (μ P : Measure ℝ) (M : ℂ) : Prop :=
  ∀ k : ℝ, M * charFun P k = charFun μ k +
    ∑ i, c i * charFun μ (k + ω i)

theorem tilt_of_integral (ω : ι → ℝ) (c : ι → ℂ) (μ P : Measure ℝ)
    [IsProbabilityMeasure μ] (M : ℂ)
    (h : ∀ k : ℝ, M * charFun P k = ∫ y : ℝ,
      (1 + ∑ i, c i * Complex.exp (ω i * (y : ℂ) * Complex.I)) *
      Complex.exp (k * (y : ℂ) * Complex.I) ∂μ) :
    Tilt ω c μ P M := by
  intro k
  let e (r y : ℝ) := Complex.exp (r * (y : ℂ) * Complex.I)
  have he (r : ℝ) : Integrable (e r) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold e; fun_prop) ?_
    filter_upwards with y
    simp [e, Complex.norm_exp]
  have hi (i : ι) : Integrable (fun y => c i * e (k + ω i) y) μ :=
    (he _).const_mul _
  have eq (y : ℝ) : (1 + ∑ i, c i * e (ω i) y) * e k y =
      e k y + ∑ i, c i * e (k + ω i) y := by
    rw [add_mul, one_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold e
    rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
    congr 2
    ring
  rw [h]
  change (∫ y, (1 + ∑ i, c i * e (ω i) y) * e k y ∂μ) = _
  simp_rw [eq]
  rw [integral_add (he _) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul, charFun_apply_real, e]

def tilted (V : ℝ → ℝ) (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity fun y => ENNReal.ofReal (V y / ∫ z, V z ∂μ)

/-- Compute the frequency shift from the actual Radon–Nikodym tilt. -/
theorem tilted_spec (ω : ι → ℝ) (c : ι → ℂ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {V : ℝ → ℝ} (hm : Measurable V) (hp : ∀ y, 0 < V y)
    (hi : Integrable V μ)
    (rep : ∀ y : ℝ, (V y : ℂ) = 1 + ∑ i, c i * Complex.exp (ω i * (y : ℂ) * Complex.I)) :
    IsProbabilityMeasure (tilted V μ) ∧ Tilt ω c μ (tilted V μ) (↑(∫ y, V y ∂μ)) := by
  let m := ∫ y, V y ∂μ
  have hmpos : 0 < m := by
    apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all μ fun y => (hp y).le) hi).mpr
    rw [show Function.support V = Set.univ from Set.eq_univ_of_forall (fun y => (hp y).ne'),
      measure_univ]
    exact zero_lt_one
  have hnn (y) := (div_pos (hp y) hmpos).le
  constructor
  · constructor
    unfold tilted
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const m) (ae_of_all _ hnn)]
    rw [integral_div, div_self hmpos.ne', ENNReal.ofReal_one]
  · apply tilt_of_integral
    intro k
    unfold tilted
    rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
      (hm.div_const m).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [ENNReal.toReal_ofReal (hnn y), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hmpos.ne', rep]

variable {ω : ι → ℝ} {w : ι → ℝ} {c : ι → ℂ}
  {μ ν P Q : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {M N : ℂ}

theorem tilt_mean (h : Tilt ω c μ P M) : M = 1 + ∑ i, c i * charFun μ (ω i) := by
  simpa using h 0

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem shift_bound (hc : ∀ i, ‖c i‖ ≤ w i) (k : ℝ) :
    ‖(∑ i, c i * charFun μ (k + ω i)) - ∑ i, c i * charFun ν (k + ω i)‖ ≤
      ∑ i, w i * gap μ ν (k + ω i) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)

theorem tilt_error (h : Tilt ω c μ P M) (g : Tilt ω c ν Q N)
    (hc : ∀ i, ‖c i‖ ≤ w i) (k : ℝ) :
    (1 - ∑ i, w i) * error μ ν P Q k ≤
      (∑ i, w i * gap μ ν (k + ω i)) +
      (∑ i, w i * gap μ ν (ω i)) + (∑ i, w i) * gap μ ν k := by
  have hm : ‖M - 1‖ ≤ ∑ i, w i := by
    rw [tilt_mean h, add_sub_cancel_left]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)).trans (hc i)
  have hn : ‖M - N‖ ≤ ∑ i, w i * gap μ ν (ω i) := by
    rw [tilt_mean h, tilt_mean g, add_sub_add_left_eq_sub]
    simpa using shift_bound (μ := μ) (ν := ν) (ω := ω) hc 0
  have eq : M * ((charFun P k - charFun Q k) - (charFun μ k - charFun ν k)) =
      ((∑ i, c i * charFun μ (k + ω i)) - ∑ i, c i * charFun ν (k + ω i)) -
      (M - N) * charFun Q k - (M - 1) * (charFun μ k - charFun ν k) := by
    rw [mul_sub, mul_sub M (charFun P k), h k]
    linear_combination -(g k)
  have hlo : 1 - ∑ i, w i ≤ ‖M‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) M
    rw [norm_one, norm_sub_rev] at hh
    linarith
  refine (mul_le_mul_of_nonneg_right hlo (norm_nonneg _)).trans ?_
  rw [← norm_mul, eq]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (shift_bound hc k) ?_)) ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)).trans hn
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)

section Energy

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

private theorem weighted_pairing {u : ℝ → X → ℝ} (k : ℝ) (s : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hi : ∀ j l, Integrable (fun x => u j x * u l x) m)
    {B : ℝ} (hB : ∀ j, (∫ x, u j x * u j x ∂m) ≤ B) :
    Integrable (fun x => (∑ i, w i * u (s i) x) * u k x) m ∧
    (∫ x, (∑ i, w i * u (s i) x) * u k x ∂m) ≤ (∑ i, w i) * B := by
  have hp (i : ι) : (∫ x, u (s i) x * u k x ∂m) ≤ B := by
    have hh := integral_mono ((hi (s i) k).const_mul (2 : ℝ))
      ((hi (s i) (s i)).add (hi k k)) (fun x => by
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (u (s i) x - u k x)])
    simp only [Pi.add_apply] at hh
    rw [integral_const_mul, integral_add (hi (s i) (s i)) (hi k k)] at hh
    linarith [hB (s i), hB k]
  have ha (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun x => w i * (u (s i) x * u k x)) m := (hi _ _).const_mul _
  simp only [Finset.sum_mul, mul_assoc]
  refine ⟨integrable_finsetSum _ ha, ?_⟩
  rw [integral_finsetSum _ ha]
  exact Finset.sum_le_sum fun i _ => by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hp i) (hw i)

variable (p q r s : X → Measure ℝ)
  [∀ x, IsProbabilityMeasure (p x)] [∀ x, IsProbabilityMeasure (q x)]
  [∀ x, IsProbabilityMeasure (r x)] [∀ x, IsProbabilityMeasure (s x)]

/-- Identification on a single full-measure set, using countably many frequencies. -/
theorem law_eq_of_modes
    (h : ∀ k : ℝ, ∀ᵐ x ∂m, gap (p x) (q x) k = 0) : p =ᵐ[m] q := by
  have hh : ∀ᵐ x ∂m, ∀ k : ℚ, gap (p x) (q x) k = 0 :=
    ae_all_iff.mpr fun k => h k
  filter_upwards [hh] with x hx
  apply Measure.ext_of_charFun
  apply (Rat.denseRange_cast (𝕜 := ℝ)).equalizer continuous_charFun continuous_charFun
  exact funext fun k => sub_eq_zero.mp (norm_eq_zero.mp (hx k))

/-- Conditional contraction for finite spectra. The hypothesis `energy` is a
uniform comparison estimate for the evolution and has to be proved separately. -/
theorem law_eq_of_energy [IsFiniteMeasure m] {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, 0 ≤ w i) (small : 3*C*(∑ i, w i) < 1 - ∑ i, w i)
    (hm : ∀ k, AEStronglyMeasurable (fun x => gap (p x) (q x) k) m)
    (tilts : ∀ᵐ x ∂m, ∃ (c : ι → ℂ) (M N : ℂ), (∀ i, ‖c i‖ ≤ w i) ∧
      Tilt ω c (p x) (r x) M ∧ Tilt ω c (q x) (s x) N)
    (energy : ∀ k, (∫ x, gap (p x) (q x) k * gap (p x) (q x) k ∂m) ≤
      C * ∫ x, error (p x) (q x) (r x) (s x) k * gap (p x) (q x) k ∂m) :
    p =ᵐ[m] q := by
  let u := fun k x => gap (p x) (q x) k
  let E := fun k => ∫ x, u k x * u k x ∂m
  let B := sSup (Set.range E)
  let d := ∑ i, w i
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => hw i
  have hl : 0 < 1 - d := lt_of_le_of_lt (by positivity) small
  have hn (k x) : 0 ≤ u k x := norm_nonneg _
  have bound (k l x) : ‖u k x * u l x‖ ≤ (4 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn _ _) (hn _ _))]
    exact (mul_le_mul (gap_le (p x) (q x) k) (gap_le (p x) (q x) l)
      (hn _ _) (by norm_num)).trans (by norm_num)
  have hi (k l) : Integrable (fun x => u k x * u l x) m :=
    (integrable_const (4 : ℝ)).mono' ((hm k).mul (hm l)) (ae_of_all _ (bound k l))
  have hb : BddAbove (Set.range E) := by
    refine ⟨∫ _ : X, (4 : ℝ) ∂m, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact integral_mono (hi k k) (integrable_const _) (fun x =>
      (le_abs_self _).trans (bound k k x))
  have hu (k) : E k ≤ B := le_csSup hb (Set.mem_range_self k)
  have hj (k) : (1-d) * E k ≤ C * (3*d*B) := by
    let e := fun x => error (p x) (q x) (r x) (s x) k
    obtain ⟨h₁,b₁⟩ := weighted_pairing k (fun i => k + ω i) hw hi hu
    obtain ⟨h₂,b₂⟩ := weighted_pairing k ω hw hi hu
    have h₃ := (hi k k).const_mul d
    have hle := integral_mono_of_nonneg
      (f := fun x => (1-d) * (e x * u k x))
      (ae_of_all m fun x => mul_nonneg hl.le (mul_nonneg (norm_nonneg _) (hn _ _)))
      ((h₁.add h₂).add h₃) (by
        filter_upwards [tilts] with x hx
        obtain ⟨c,M,N,hc,hp,hq⟩ := hx
        have h := mul_le_mul_of_nonneg_right (tilt_error hp hq hc k) (hn k x)
        simp only [Pi.add_apply, add_mul, mul_assoc] at h ⊢
        exact h)
    simp only [Pi.add_apply] at hle
    rw [integral_const_mul, integral_add (f := fun x => (∑ i, w i * u (k + ω i) x) * u k x +
      (∑ i, w i * u (ω i) x) * u k x) (h₁.add h₂) h₃, integral_add h₁ h₂,
      integral_const_mul] at hle
    have hbk : d * E k ≤ d * B := mul_le_mul_of_nonneg_left (hu k) hd
    have haux : (1-d) * (∫ x, e x * u k x ∂m) ≤ 3*d*B := by
      unfold E at hbk
      unfold d at *
      linarith only [hle,b₁,b₂,hbk]
    refine (mul_le_mul_of_nonneg_left (energy k) hl.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left haux hC
  have hB : B ≤ 0 := by
    have hle : B ≤ C * (3*d*B) / (1-d) :=
      csSup_le (Set.range_nonempty E) (by
        rintro _ ⟨k,rfl⟩
        rw [le_div_iff₀ hl, mul_comm]
        exact hj k)
    by_contra! hpos
    have hh := (le_div_iff₀ hl).mp hle
    change 3*C*d < 1-d at small
    linarith only [mul_lt_mul_of_pos_right small hpos, hh]
  apply law_eq_of_modes p q
  intro k
  have hnn : 0 ≤ᵐ[m] (fun x => u k x * u k x) := ae_of_all _ fun x => mul_self_nonneg _
  have hz : E k = 0 := le_antisymm ((hu k).trans hB) (integral_nonneg_of_ae hnn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn (hi k k)).mp hz] with x hx
  exact mul_self_eq_zero.mp hx

/-- Conditional uniqueness with the normalized multipliers computed from the
two laws. Coefficients may vary arbitrarily with the base point subject to
a common summable bound. The set of shifts is fixed and finite. -/
theorem law_eq_of_tilted_energy [IsFiniteMeasure m] {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, 0 ≤ w i) (small : 3*C*(∑ i, w i) < 1 - ∑ i, w i)
    (hm : ∀ k, AEStronglyMeasurable (fun x => gap (p x) (q x) k) m)
    (V : X → ℝ → ℝ) (c : X → ι → ℂ)
    (hV : ∀ x, Measurable (V x)) (hp : ∀ x y, 0 < V x y)
    (hi : ∀ x, Integrable (V x) (p x)) (hj : ∀ x, Integrable (V x) (q x))
    (hc : ∀ x i, ‖c x i‖ ≤ w i)
    (rep : ∀ x (y : ℝ), (V x y : ℂ) =
      1 + ∑ i, c x i * Complex.exp (ω i * (y : ℂ) * Complex.I))
    (energy : ∀ k,
      let u := fun x => gap (p x) (q x) k
      let e := fun x => error (p x) (q x) (tilted (V x) (p x)) (tilted (V x) (q x)) k
      Integrable (fun x => e x * u x) m ∧
      (∫ x, u x * u x ∂m) ≤ C * ∫ x, e x * u x ∂m) :
    p =ᵐ[m] q := by
  have ha (x) := tilted_spec ω (c x) (p x) (hV x) (hp x) (hi x) (rep x)
  have hb (x) := tilted_spec ω (c x) (q x) (hV x) (hp x) (hj x) (rep x)
  let _ : ∀ x, IsProbabilityMeasure (tilted (V x) (p x)) := fun x => (ha x).1
  let _ : ∀ x, IsProbabilityMeasure (tilted (V x) (q x)) := fun x => (hb x).1
  exact law_eq_of_energy (ω := ω) p q (fun x => tilted (V x) (p x))
    (fun x => tilted (V x) (q x)) hC hw small hm
    (ae_of_all _ fun x => ⟨c x,_,_,hc x,(ha x).2,(hb x).2⟩) (fun k => (energy k).2)

end Energy
end
end LSV.Calibration.Comparison.Frequency
