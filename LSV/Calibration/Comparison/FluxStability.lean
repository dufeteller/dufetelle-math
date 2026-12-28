/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Stability of the four normalized fluxes

We work with two densities on the same factor space, with no restriction
on their common dominating measure. In particular it can be their sum.
The conditional variance means of the two laws are computed separately.
-/

open MeasureTheory Real Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LSV.Calibration.Comparison
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Interpolate between a moment budget and a discrepancy. -/
def interpolate (t u d : ℝ) : ℝ := u ^ (1-t) * d ^ t

theorem interpolate_nonneg {S D : ℝ} (t : ℝ) (hS : 0 ≤ S) (hD : 0 ≤ D) :
    0 ≤ interpolate t S D :=
  mul_nonneg (Real.rpow_nonneg hS _) (Real.rpow_nonneg hD _)

theorem interpolate_antitone {t s S D : ℝ} (ht : 0 ≤ t) (hst : t ≤ s)
    (hs : s ≤ 1) (hD : 0 ≤ D) (h : D ≤ S) :
    interpolate s S D ≤ interpolate t S D := by
  have hS := hD.trans h
  unfold interpolate
  calc
    _ = S ^ (1-s) * (D ^ (s-t) * D ^ t) := by
      rw [← Real.rpow_add_of_nonneg hD (sub_nonneg.mpr hst) ht, sub_add_cancel]
    _ ≤ S ^ (1-s) * (S ^ (s-t) * D ^ t) := by
      gcongr
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_add_of_nonneg hS (sub_nonneg.mpr hs)
        (sub_nonneg.mpr hst), sub_add_sub_cancel]

private theorem root_mem {f : Ω → ℝ} {a : ℝ}
    (hi : Integrable f μ) (hf : ∀ x, 0 ≤ f x) (ha : 0 < a) :
    MemLp (fun x => f x ^ a) (ENNReal.ofReal a⁻¹) μ := by
  have h : AEStronglyMeasurable (fun x => f x ^ a) μ :=
    (hi.aemeasurable.pow_const a).aestronglyMeasurable
  apply (integrable_norm_rpow_iff h (ENNReal.ofReal_pos.mpr (inv_pos.mpr ha)).ne'
      ENNReal.ofReal_ne_top).mp
  refine hi.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf x) _),
    ENNReal.toReal_ofReal (inv_pos.mpr ha).le, ← Real.rpow_mul (hf x),
    mul_inv_cancel₀ ha.ne', Real.rpow_one]

/-- The outer Hölder step works with any measure, including a restriction in time. -/
theorem integral_interpolate {S D : Ω → ℝ} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hs : ∀ x, 0 ≤ S x) (hd : ∀ x, 0 ≤ D x)
    (hi : Integrable S μ) (hj : Integrable D μ) :
    Integrable (fun x => interpolate t (S x) (D x)) μ ∧
    (∫ x, interpolate t (S x) (D x) ∂μ) ≤
      interpolate t (∫ x, S x ∂μ) (∫ x, D x ∂μ) := by
  have hp := sub_pos.mpr ht'
  have cp : Real.HolderConjugate (1-t)⁻¹ t⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ hp).mpr (by linarith), by simp⟩
  have hf := root_mem hi hs hp
  have hg := root_mem hj hd ht
  have e := integral_mul_le_Lp_mul_Lq_of_nonneg cp
    (ae_of_all _ fun x => Real.rpow_nonneg (hs x) _) (ae_of_all _ fun x =>
      Real.rpow_nonneg (hd x) _) hf hg
  have hfi : (fun x => (S x ^ (1-t)) ^ (1-t)⁻¹) = S := by
    funext x
    rw [← Real.rpow_mul (hs x), mul_inv_cancel₀ hp.ne', Real.rpow_one]
  have hgi : (fun x => (D x ^ t) ^ t⁻¹) = D := by
    funext x
    rw [← Real.rpow_mul (hd x), mul_inv_cancel₀ ht.ne', Real.rpow_one]
  rw [hfi, hgi, one_div, one_div, inv_inv, inv_inv] at e
  refine ⟨?_, e⟩
  apply ((hi.const_mul (1-t)).add (hj.const_mul t)).mono_nonneg
  · exact (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  · exact ae_of_all _ fun x => interpolate_nonneg t (hs x) (hd x)
  · exact ae_of_all _ fun x =>
      Real.geom_mean_le_arith_mean2_weighted hp.le ht.le (hs x) (hd x) (by ring)

private theorem weighted_estimate {P d : Ω → ℝ} {a S : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hp : ∀ y, 0 ≤ P y) (hd : ∀ y, 0 ≤ d y) (hi : Integrable d μ)
    (hj : Integrable (fun y => P y * d y) μ) (hs : ∫ y, P y * d y ∂μ ≤ S) :
    Integrable (fun y => P y ^ a * d y) μ ∧
    (∫ y, P y ^ a * d y ∂μ) ≤ interpolate (1-a) S (∫ y, d y ∂μ) := by
  obtain ⟨hi', he⟩ := integral_interpolate (sub_pos.mpr ha') (by linarith)
    (fun y => mul_nonneg (hp y) (hd y)) hd hj hi
  have eq : (fun y => interpolate (1-a) (P y * d y) (d y)) =
      (fun y => P y ^ a * d y) := by
    funext y
    unfold interpolate
    rw [sub_sub_cancel, Real.mul_rpow (hp y) (hd y), mul_assoc,
      ← Real.rpow_add_of_nonneg (hd y) ha.le (sub_nonneg.mpr ha'.le),
      add_sub_cancel, Real.rpow_one]
  rw [eq] at hi' he
  refine ⟨hi', he.trans ?_⟩
  unfold interpolate
  rw [sub_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (integral_nonneg fun y => mul_nonneg (hp y) (hd y)) hs ha.le)
      (Real.rpow_nonneg (integral_nonneg hd) _)

/-- Data on a single conditional law. The moment is tied to the density. -/
structure Fibre (μ : Measure Ω) (V R f : Ω → ℝ) (M : ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ f y
  integrable : Integrable f μ
  unitMass : ∫ y, f y ∂μ = 1
  momentInt : Integrable (fun y => V y * f y) μ
  moment : ∫ y, V y * f y ∂μ = M
  pos : 0 < M
  budgetInt : Integrable (fun y => R y * f y) μ

/-- The factor cost can absorb the constants from (7) and (10) of the
calibration paper. No global maximum of the multiplier is required. -/
structure Bounds (V R b η : Ω → ℝ) (h β : ℝ) : Prop where
  one_lt : 1 < h
  lt_beta : h < β
  one_le : ∀ y, 1 ≤ R y
  pos : ∀ y, 0 < V y
  ratio : ∀ y z, (V y / V z) ^ β ≤ R y + R z
  growth : ∀ y, (|b y| + (η y)^2) ^ h ≤ R y

variable {V R f g b η : Ω → ℝ} {M N h β : ℝ}

theorem Fibre.budget_one (F : Fibre μ V R f M) (hR : ∀ y, 1 ≤ R y) :
    1 ≤ ∫ y, R y * f y ∂μ := by
  conv_lhs => rw [← F.unitMass]
  exact integral_mono F.integrable F.budgetInt
    (fun y => le_mul_of_one_le_left (F.nonneg y) (hR y))

theorem Fibre.norm_mass (F : Fibre μ V R f M) :
    Integrable (fun y => V y / M * f y) μ ∧ (∫ y, V y / M * f y ∂μ) = 1 := by
  have he : (fun y => V y / M * f y) = (fun y => M⁻¹ * (V y * f y)) := by
    funext y
    ring
  rw [he, integral_const_mul, F.moment, inv_mul_cancel₀ F.pos.ne']
  exact ⟨F.momentInt.const_mul _, rfl⟩

private theorem tangent_ratio {x z m p : ℝ} (hx : 0 < x) (hz : 0 < z)
    (hm : 0 < m) (hp : 0 < p) :
    (x/m)^p * (1+p - (p/m)*z) ≤ (x/z)^p := by
  have hzm := div_pos hz hm
  have h₁ : 1+p-p/m*z ≤ (m/z)^p := by
    rw [Real.rpow_def_of_pos (div_pos hm hz), show m/z = (z/m)⁻¹ from (inv_div ..).symm, Real.log_inv]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h₂ := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hzm) hp.le
    rw [show p/m*z = z/m*p by ring]
    linarith
  calc
    _ ≤ (x/m)^p * (m/z)^p :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by
      rw [← Real.mul_rpow (div_pos hx hm).le (div_pos hm hz).le, div_mul_div_cancel₀ hm.ne']

/-- Jensen on the reciprocal moment, proved by an affine minorant. -/
theorem normalized_power_le (H : Bounds V R b η h β) (F : Fibre μ V R f M) (y : Ω) :
    (V y/M)^β ≤ R y + ∫ z, R z*f z ∂μ := by
  have hβ : 0 < β := by linarith [H.lt_beta,H.one_lt]
  have hi := ((F.integrable.const_mul (1+β)).sub
    (F.momentInt.const_mul (β/M))).const_mul ((V y/M)^β)
  have hj := (F.integrable.const_mul (R y)).add F.budgetInt
  have u := integral_mono hi hj (fun z => by
    change (V y/M)^β * ((1+β)*f z - β/M*(V z*f z)) ≤ R y*f z + R z*f z
    have hu := mul_le_mul_of_nonneg_right
      ((tangent_ratio (H.pos y) (H.pos z) F.pos hβ).trans (H.ratio y z)) (F.nonneg z)
    linarith only [hu])
  simp only [Pi.sub_apply, Pi.add_apply] at u
  rw [integral_const_mul, integral_sub (F.integrable.const_mul _) (F.momentInt.const_mul _),
    integral_add (F.integrable.const_mul _) F.budgetInt, integral_const_mul, integral_const_mul,
    integral_const_mul, F.unitMass, F.moment, div_mul_cancel₀ _ F.pos.ne'] at u
  simpa only [mul_one, add_sub_cancel_right] using u

/-- Combined cost at one base point. -/
def budget (μ : Measure Ω) (R f g : Ω → ℝ) : ℝ :=
  3 * ((∫ y, R y*f y ∂μ) + (∫ y, R y*g y ∂μ))

def distance (μ : Measure Ω) (f g : Ω → ℝ) : ℝ := ∫ y, |f y-g y| ∂μ

theorem distance_bounds (H : Bounds V R b η h β) (F : Fibre μ V R f M)
    (G : Fibre μ V R g N) :
    0 ≤ distance μ f g ∧ distance μ f g ≤ budget μ R f g ∧ 1 ≤ budget μ R f g := by
  have hd := integral_mono (F.integrable.sub G.integrable).abs (F.integrable.add G.integrable)
    (fun y => show |f y - g y| ≤ f y + g y by
      rw [abs_le]; constructor <;> linarith [F.nonneg y, G.nonneg y])
  simp only [Pi.add_apply, Pi.sub_apply] at hd
  rw [integral_add F.integrable G.integrable,F.unitMass,G.unitMass] at hd
  have hh : 6 ≤ budget μ R f g := by
    unfold budget
    linarith [F.budget_one H.one_le, G.budget_one H.one_le]
  exact ⟨integral_nonneg (fun _ => abs_nonneg _), hd.trans (by linarith), by linarith⟩

private theorem density_cost (H : Bounds V R b η h β) (F : Fibre μ V R f M)
    (G : Fibre μ V R g N) :
    ∃ P : Ω → ℝ, (∀ y, 1 ≤ P y) ∧ (∀ y, R y ≤ P y) ∧
      (∀ y, (V y/M)^β ≤ P y) ∧
      Integrable (fun y => P y * |f y - g y|) μ ∧
      (∫ y, P y * |f y - g y| ∂μ) ≤ budget μ R f g ∧
      Integrable (fun y => P y * g y) μ ∧
      (∫ y, P y * g y ∂μ) ≤ budget μ R f g := by
  let r := ∫ y, R y*f y ∂μ
  let u := ∫ y, R y*g y ∂μ
  let P := fun y => R y + r
  have hr : 1 ≤ r := F.budget_one H.one_le
  have hu : 1 ≤ u := G.budget_one H.one_le
  have hp (y) : 1 ≤ P y := by unfold P; linarith [H.one_le y]
  refine ⟨P, hp, (fun y => le_add_of_nonneg_right (by linarith)), normalized_power_le H F,
    ?_⟩
  have eq {p : Ω → ℝ} {a : ℝ} (L : Fibre μ V R p a) :
      Integrable (fun y => P y * p y) μ ∧
      (∫ y, P y * p y ∂μ) = (∫ y, R y * p y ∂μ) + r := by
    simp only [P, add_mul]
    rw [integral_add L.budgetInt (L.integrable.const_mul _), integral_const_mul, L.unitMass, mul_one]
    exact ⟨L.budgetInt.add (L.integrable.const_mul _), rfl⟩
  have he (y) : P y * |f y-g y| ≤ P y*f y + P y*g y := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (hp y))
    rw [abs_le]
    constructor <;> linarith [F.nonneg y, G.nonneg y]
  have hi := ((eq F).1.sub (eq G).1).abs
  have hD : Integrable (fun y => P y * |f y-g y|) μ := hi.congr (ae_of_all _ fun y => by
    simp only [Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg (zero_le_one.trans (hp y))])
  refine ⟨hD, ?_, (eq G).1, ?_⟩
  · have hh := integral_mono hD ((eq F).1.add (eq G).1) he
    simp only [Pi.add_apply] at hh
    rw [integral_add (eq F).1 (eq G).1, (eq F).2, (eq G).2] at hh
    change r + r + (u + r) ≥ _ at hh
    change _ ≤ 3*(r+u)
    linarith
  · rw [(eq G).2]
    change u + r ≤ 3*(r+u)
    linarith

private theorem inv_exp {s : ℝ} (h : 1 < s) : 0 < 1/s ∧ 1/s < 1 :=
  ⟨by positivity, (div_lt_self zero_lt_one h)⟩

private theorem take_root {x P t : ℝ} (hx : 0 ≤ x) (ht : 0 < t)
    (h : x ^ t ≤ P) : x ≤ P ^ (1 / t) := by
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h (by positivity : 0 ≤ 1 / t)
  rwa [← Real.rpow_mul hx, mul_one_div_cancel ht.ne', Real.rpow_one] at h'

private theorem weighted_gap (H : Bounds V R b η h β) (F : Fibre μ V R f M)
    (G : Fibre μ V R g N) :
    (1 - N / M) ≤ interpolate (1-1/β) (budget μ R f g) (distance μ f g) ∧
    (∫ y, V y / M * |f y - g y| ∂μ) ≤
      interpolate (1-1/β) (budget μ R f g) (distance μ f g) := by
  obtain ⟨P, hp, _, hy, hi, hs, _⟩ := density_cost H F G
  have hb := H.one_lt.trans H.lt_beta
  obtain ⟨hj, he⟩ := weighted_estimate (inv_exp hb).1 (inv_exp hb).2
    (fun y => zero_le_one.trans (hp y)) (fun y => abs_nonneg (f y-g y))
    (F.integrable.sub G.integrable).abs hi hs
  have h₁ (y) := div_pos (H.pos y) F.pos
  have hu := integral_mono_of_nonneg (μ := μ) (f := fun y => V y/M * |f y-g y|)
    (ae_of_all _ fun y => mul_nonneg (h₁ y).le (abs_nonneg _)) hj (ae_of_all _ fun y =>
      mul_le_mul_of_nonneg_right (take_root (h₁ y).le (zero_lt_one.trans hb) (hy y))
        (abs_nonneg _))
  refine ⟨?_, hu.trans he⟩
  have hg : Integrable (fun y => V y/M*g y) μ ∧ (∫ y, V y/M*g y ∂μ) = N/M := by
    have e : (fun y => V y/M*g y) = (fun y => M⁻¹*(V y*g y)) := by funext y; ring
    rw [e, integral_const_mul, G.moment, div_eq_inv_mul]
    exact ⟨G.momentInt.const_mul _,rfl⟩
  have hl := integral_mono (F.norm_mass.1.sub hg.1) hj (fun y => by
    change V y/M*f y - V y/M*g y ≤ P y ^ (1/β) * |f y-g y|
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (h₁ y).le).trans
      (mul_le_mul_of_nonneg_right (take_root (h₁ y).le (zero_lt_one.trans hb) (hy y))
        (abs_nonneg _)))
  simp only [Pi.sub_apply] at hl
  rw [integral_sub F.norm_mass.1 hg.1, F.norm_mass.2, hg.2] at hl
  exact hl.trans he

private theorem density_comm (μ : Measure Ω) (R f g : Ω → ℝ) :
    budget μ R f g = budget μ R g f ∧ distance μ f g = distance μ g f := by
  unfold budget distance
  exact ⟨by rw [add_comm], integral_congr_ae (ae_of_all _ fun y => abs_sub_comm _ _)⟩

private theorem ordered_variance (H : Bounds V R b η h β) (F : Fibre μ V R f M)
    (G : Fibre μ V R g N) (hn : N ≤ M) :
    distance μ (fun y => V y/M*f y) (fun y => V y/N*g y) ≤
      2 * interpolate (1-1/β) (budget μ R f g) (distance μ f g) := by
  have h₁ (y) := div_pos (H.pos y) F.pos
  have hd : 0 ≤ 1 - N/M := sub_nonneg.mpr ((div_le_one F.pos).mpr hn)
  have hg := G.norm_mass.1.const_mul (1-N/M)
  have hi : Integrable (fun y => V y/M*|f y-g y|) μ :=
    ((F.momentInt.sub G.momentInt).abs.const_mul M⁻¹).congr (ae_of_all _ fun y => by
      simp only [Pi.sub_apply, ← mul_sub, abs_mul, abs_of_pos (H.pos y)]
      ring)
  have hh := integral_mono ((F.norm_mass.1.sub G.norm_mass.1).abs)
    (hi.add hg) (fun y => by
      change |V y/M*f y - V y/N*g y| ≤ V y/M*|f y-g y| + (1-N/M)*(V y/N*g y)
      have e : V y/M*f y - V y/N*g y =
          V y/M*(f y-g y) - (1-N/M)*(V y/N*g y) := by
        have := G.pos
        have := F.pos
        field_simp
        ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (h₁ y), abs_of_nonneg
        (mul_nonneg hd (mul_nonneg (div_pos (H.pos y) G.pos).le (G.nonneg y)))])
  simp only [Pi.sub_apply, Pi.add_apply] at hh
  rw [integral_add hi hg, integral_const_mul, G.norm_mass.2, mul_one] at hh
  obtain ⟨h₂,h₃⟩ := weighted_gap H F G
  exact hh.trans (by linarith)

theorem normalized_variance_stability (H : Bounds V R b η h β)
    (F : Fibre μ V R f M) (G : Fibre μ V R g N) :
    distance μ (fun y => V y/M*f y) (fun y => V y/N*g y) ≤
      2 * interpolate (1-1/β) (budget μ R f g) (distance μ f g) := by
  rcases le_total N M with hn | hm
  · exact ordered_variance H F G hn
  rw [(density_comm μ R _ _).2, (density_comm μ R f g).1, (density_comm μ R f g).2]
  exact ordered_variance H G F hm

/-- Exponent in the total flux estimate. -/
def fluxExponent (h β : ℝ) : ℝ :=
  min (1-1/h) ((1-1/(2*h)) * (1-1/β))

theorem fluxExponent_bounds (hh : 1 < h) (hb : h < β) :
    0 < fluxExponent h β ∧ fluxExponent h β ≤ 1 - 1/h ∧ 1 - 1/h ≤ 1 - 1/β ∧
    1 - 1/β < 1 := by
  have ha := inv_exp hh
  have hc := inv_exp (hh.trans hb)
  have he := inv_exp (by linarith : 1 < 2*h)
  exact ⟨lt_min (by linarith) (mul_pos (by linarith) (by linarith)),
    min_le_left _ _, sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hb.le) _,
    by linarith⟩

private theorem mixed_remainder {S D δ : ℝ} (hh : 1 < h) (hb : h < β)
    (hs : 1 ≤ S) (hd : 0 ≤ D) (hds : D ≤ S)
    (hδ : 0 ≤ δ) (hu : δ ≤ 1) (he : δ ≤ interpolate (1-1/β) S D) :
    δ * S ^ (1 / (2*h)) ≤ interpolate (fluxExponent h β) S D := by
  have hp := inv_exp (hh.trans hb)
  have h2 := inv_exp (by linarith : 1 < 2*h)
  let t := 1-1/(2*h)
  let w := 1-1/β
  have ht : 0 < t := sub_pos.mpr h2.2
  have ht' : t ≤ 1 := sub_le_self _ h2.1.le
  have hw : 0 < w := sub_pos.mpr hp.2
  have hw' : w ≤ 1 := sub_le_self _ hp.1.le
  have hu' : δ ≤ δ^t := by
    simpa using Real.rpow_le_rpow_of_exponent_ge_of_imp hδ hu ht' (by simp)
  have hS := zero_le_one.trans hs
  have hδ' : δ ≤ (S^(1-w)*D^w)^t :=
    hu'.trans (Real.rpow_le_rpow hδ he ht.le)
  calc
    _ ≤ (S^(1-w)*D^w)^t * S ^ (1/(2*h)) :=
      mul_le_mul_of_nonneg_right hδ' (by positivity)
    _ = interpolate (t*w) S D := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hS, ← Real.rpow_mul hd,
        mul_right_comm, ← Real.rpow_add_of_nonneg hS (mul_nonneg (sub_nonneg.mpr hw') ht.le) h2.1.le]
      unfold interpolate
      rw [show (1-w)*t + 1/(2*h) = 1-t*w by unfold t; ring, mul_comm w t]
    _ ≤ _ := interpolate_antitone (fluxExponent_bounds hh hb).1.le (min_le_right _ _)
      ((mul_le_of_le_one_left hw.le ht').trans hw') hd hds

private theorem correction_integral {P : Ω → ℝ} {S : ℝ}
    (H : Bounds V R b η h β) (G : Fibre μ V R g N)
    (hp : ∀ y, 1 ≤ P y) (hi : Integrable (fun y => P y * g y) μ)
    (hs : ∫ y, P y * g y ∂μ ≤ S) :
    Integrable (fun y => √(P y ^ (1/h) * g y) * √(V y/N * g y)) μ ∧
    (∫ y, √(P y ^ (1/h) * g y) * √(V y/N * g y) ∂μ) ≤ S ^ (1/(2*h)) := by
  have hh := inv_exp H.one_lt
  obtain ⟨hj, he⟩ := weighted_estimate hh.1 hh.2 (fun y => zero_le_one.trans (hp y))
    G.nonneg G.integrable hi hs
  unfold interpolate at he
  rw [sub_sub_cancel,G.unitMass, Real.one_rpow, mul_one] at he
  have ha (y) := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hp y)) (1/h)) (G.nonneg y)
  have hg (y) := mul_nonneg (div_pos (H.pos y) G.pos).le (G.nonneg y)
  obtain ⟨hI, hc⟩ := integral_interpolate (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) ha hg hj G.norm_mass.1
  have hS := (integral_nonneg (fun y => mul_nonneg (zero_le_one.trans (hp y)) (G.nonneg y))).trans hs
  simp only [interpolate, show (1:ℝ)-1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at hc hI
  rw [G.norm_mass.2, Real.sqrt_one, mul_one] at hc
  refine ⟨hI,hc.trans ((Real.sqrt_le_sqrt he).trans ?_)⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS, show (1/h)*(1/2) = 1/(2*h) by ring]

private theorem mixed_point {p w z r a c d e : ℝ} (hp : 0 ≤ p) (hz : 0 ≤ z)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (he : 0 ≤ e)
    (hη : a ^ 2 ≤ p) (hc : |c| ≤ |a|) (hw' : w ≤ p) (hrw : w = r * z) :
    |c * √w * d - c * √z * e| ≤
      p * |d-e| + (1-r) * (√(p*e) * √(z*e)) := by
  have ha := hc.trans (show |a| ≤ √p by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hη)
  have heq : c * √w * d - c * √z * e =
      c * √w * (d-e) - (1-√r)*(c * √z * e) := by
    rw [hrw,Real.sqrt_mul hr]
    ring
  have hb : √r ≤ 1 := Real.sqrt_le_one.mpr hr'
  have hl : r ≤ √r := by nlinarith [Real.sq_sqrt hr,Real.sqrt_nonneg r]
  rw [heq]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact (mul_le_mul ha (Real.sqrt_le_sqrt hw') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
      (Real.mul_self_sqrt hp).le
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hb), abs_mul, abs_mul, abs_of_nonneg he,
      abs_of_nonneg (Real.sqrt_nonneg z), Real.sqrt_mul hp, Real.sqrt_mul hz,
      mul_mul_mul_comm (√p) (√e), Real.mul_self_sqrt he]
    gcongr

/-- The factor variation and covariance terms, at unit local variance. -/
def factorCost (V b η ρ f g : Ω → ℝ) (M N : ℝ) (y : Ω) : ℝ :=
  (|b y| + (η y)^2) * |f y-g y| +
    |ρ y * η y * √(V y/M) * f y - ρ y * η y * √(V y/N) * g y|

private theorem factor_point {P : Ω → ℝ} {ρ : Ω → ℝ}
    (H : Bounds V R b η h β) (G : Fibre μ V R g N)
    (hM : 0 < M) (hn : N ≤ M) (hρ : ∀ y, |ρ y| ≤ 1)
    (hp : ∀ y, 1 ≤ P y) (hu : ∀ y, R y ≤ P y) (hw : ∀ y, (V y/M)^β ≤ P y)
    (y : Ω) :
    factorCost V b η ρ f g M N y ≤
      2 * (P y ^ (1/h) * |f y-g y|) +
      (1-N/M) * (√(P y ^ (1/h) * g y) * √(V y/N*g y)) := by
  have hx := take_root (by positivity) (zero_lt_one.trans H.one_lt)
    ((H.growth y).trans (hu y))
  have hrw : V y/M = N/M*(V y/N) := by
    have := G.pos
    field_simp
  have hw' := (take_root (div_pos (H.pos y) hM).le
      (zero_lt_one.trans (H.one_lt.trans H.lt_beta)) (hw y)).trans
        (Real.rpow_le_rpow_of_exponent_le (hp y)
          (one_div_le_one_div_of_le (zero_lt_one.trans H.one_lt) H.lt_beta.le))
  have hc : |ρ y * η y| ≤ |η y| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hρ y)
  have he := mixed_point (Real.rpow_nonneg (zero_le_one.trans (hp y)) _)
    (div_pos (H.pos y) G.pos).le (div_pos G.pos hM).le
    ((div_le_one hM).mpr hn) (G.nonneg y)
    ((le_add_of_nonneg_left (abs_nonneg _)).trans hx) hc hw' hrw (d := f y)
  unfold factorCost
  linarith only [he, mul_le_mul_of_nonneg_right hx (abs_nonneg (f y-g y))]

variable {ρ : Ω → ℝ}

private theorem factor_ordered (H : Bounds V R b η h β) (F : Fibre μ V R f M)
    (G : Fibre μ V R g N) (hn : N ≤ M) (hρ : ∀ y, |ρ y| ≤ 1)
    (hm : AEStronglyMeasurable (factorCost V b η ρ f g M N) μ) :
    Integrable (factorCost V b η ρ f g M N) μ ∧
    (∫ y, factorCost V b η ρ f g M N y ∂μ) ≤
      3 * interpolate (fluxExponent h β) (budget μ R f g) (distance μ f g) := by
  obtain ⟨P, hp, hu, hw, hi, hs, hj, hk⟩ := density_cost H F G
  have hh := inv_exp H.one_lt
  obtain ⟨hd, hds, hs'⟩ := distance_bounds H F G
  obtain ⟨ha, he, _⟩ := fluxExponent_bounds H.one_lt H.lt_beta
  obtain ⟨hI, he'⟩ := weighted_estimate hh.1 hh.2 (fun y => zero_le_one.trans (hp y))
    (fun y => abs_nonneg (f y-g y)) (F.integrable.sub G.integrable).abs hi hs
  obtain ⟨hJ, hc⟩ := correction_integral H G hp hj hk
  have hδ := sub_nonneg.mpr ((div_le_one F.pos).mpr hn)
  have hc' := (mul_le_mul_of_nonneg_left hc hδ).trans
    (mixed_remainder H.one_lt H.lt_beta hs' hd hds hδ
      (sub_le_self 1 (div_pos G.pos F.pos).le) (weighted_gap H F G).1)
  have hb := he'.trans (interpolate_antitone ha.le he (sub_le_self 1 hh.1.le) hd hds)
  have hl := (hI.const_mul 2).add (hJ.const_mul (1-N/M))
  have hm' := hl.mono_nonneg hm (ae_of_all _ fun y => by unfold factorCost; positivity)
    (ae_of_all _ (factor_point (f := f) H G F.pos hn hρ hp hu hw))
  have hi' := integral_mono hm' hl (factor_point (f := f) H G F.pos hn hρ hp hu hw)
  simp only [Pi.add_apply] at hi'
  rw [integral_add (hI.const_mul _) (hJ.const_mul _), integral_const_mul, integral_const_mul] at hi'
  exact ⟨hm', hi'.trans (by unfold distance at *; linarith only [hb,hc'])⟩

/-- Small and large conditional means play symmetric roles. -/
theorem factor_stability (H : Bounds V R b η h β) (F : Fibre μ V R f M)
    (G : Fibre μ V R g N) (hρ : ∀ y, |ρ y| ≤ 1)
    (hm : AEStronglyMeasurable (factorCost V b η ρ f g M N) μ) :
    Integrable (factorCost V b η ρ f g M N) μ ∧
    (∫ y, factorCost V b η ρ f g M N y ∂μ) ≤
      3 * interpolate (fluxExponent h β) (budget μ R f g) (distance μ f g) := by
  rcases le_total N M with hn | hn
  · exact factor_ordered H F G hn hρ hm
  have eq : factorCost V b η ρ f g M N = factorCost V b η ρ g f N M := by
    funext y
    unfold factorCost
    rw [abs_sub_comm (f y), abs_sub_comm (ρ y * η y * √(V y/M) * f y)]
  rw [eq] at hm ⊢
  rw [(density_comm μ R f g).1, (density_comm μ R f g).2]
  exact factor_ordered H G F hn hρ hm

/-- Sum of absolute discrepancies of the price variance, the drift
and variance of the factor, and the cross covariance. -/
def fluxCost (a : ℝ) (V b η ρ f g : Ω → ℝ) (M N : ℝ) (y : Ω) : ℝ :=
  a * |V y/M*f y - V y/N*g y| + ((|b y| + (η y)^2) * |f y-g y| +
    √a * |ρ y * η y * √(V y/M) * f y - ρ y * η y * √(V y/N) * g y|)

theorem fluxCost_stability {a A : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A) (hA : 1 ≤ A)
    (H : Bounds V R b η h β) (F : Fibre μ V R f M)
    (G : Fibre μ V R g N) (hρ : ∀ y, |ρ y| ≤ 1)
    (hv : Measurable V) (hb : Measurable b) (hη : Measurable η) (hr : Measurable ρ) :
    Integrable (fluxCost a V b η ρ f g M N) μ ∧
    (∫ y, fluxCost a V b η ρ f g M N y ∂μ) ≤
      5*A * interpolate (fluxExponent h β) (budget μ R f g) (distance μ f g) := by
  have hf := F.integrable.aemeasurable
  have hg := G.integrable.aemeasurable
  have hmf : AEStronglyMeasurable (factorCost V b η ρ f g M N) μ := by
    apply AEMeasurable.aestronglyMeasurable
    unfold factorCost
    fun_prop
  have hmc : AEStronglyMeasurable (fluxCost a V b η ρ f g M N) μ := by
    apply AEMeasurable.aestronglyMeasurable
    unfold fluxCost
    fun_prop
  obtain ⟨hl, he⟩ := factor_stability H F G hρ hmf
  have hi := ((F.norm_mass.1.sub G.norm_mass.1).abs.add hl).const_mul A
  have hq : √a ≤ A := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hpt (y) : fluxCost a V b η ρ f g M N y ≤ A *
      (|V y/M*f y - V y/N*g y| + factorCost V b η ρ f g M N y) := by
    unfold fluxCost factorCost
    rw [mul_add A, mul_add A]
    exact add_le_add (mul_le_mul_of_nonneg_right ha' (abs_nonneg _))
      (add_le_add (le_mul_of_one_le_left (by positivity) hA)
        (mul_le_mul_of_nonneg_right hq (abs_nonneg _)))
  have hj := hi.mono_nonneg hmc (ae_of_all _ fun y => by unfold fluxCost; positivity)
    (ae_of_all _ hpt)
  have hc := integral_mono hj hi hpt
  simp only [Pi.add_apply] at hc
  rw [integral_const_mul, integral_add (F.norm_mass.1.sub G.norm_mass.1).abs hl] at hc
  obtain ⟨hd,hs,_⟩ := distance_bounds H F G
  obtain ⟨ht, ht', hu, hu'⟩ := fluxExponent_bounds H.one_lt H.lt_beta
  have hw := (normalized_variance_stability H F G).trans (mul_le_mul_of_nonneg_left
    (interpolate_antitone ht.le (ht'.trans hu) hu'.le hd hs) (by norm_num))
  refine ⟨hj, hc.trans ?_⟩
  calc
    _ ≤ A * (2 * interpolate (fluxExponent h β) (budget μ R f g) (distance μ f g) +
        3 * interpolate (fluxExponent h β) (budget μ R f g) (distance μ f g)) :=
      mul_le_mul_of_nonneg_left (add_le_add hw he) (by linarith)
    _ = _ := by ring

section Integration
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Integrating a conditional interpolation estimate requires only the
measurability of the two discrepancies and the integrability of the budget. -/
theorem integrate_estimate {J S D : X → ℝ} {a A : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hA : 0 ≤ A) (hj : AEStronglyMeasurable J ν) (hd : AEStronglyMeasurable D ν)
    (hs : Integrable S ν)
    (he : ∀ᵐ x ∂ν, 0 ≤ J x ∧ 0 ≤ D x ∧ D x ≤ S x ∧ J x ≤ A * interpolate a (S x) (D x)) :
    Integrable J ν ∧ Integrable D ν ∧
    (∫ x, J x ∂ν) ≤ A * interpolate a (∫ x, S x ∂ν) (∫ x, D x ∂ν) := by
  have hi := hs.mono_nonneg hd (he.mono fun _ hx => hx.2.1) (he.mono fun _ hx => hx.2.2.1)
  have heq : ∀ᵐ x ∂ν, |D x| = D x ∧ |S x| = S x :=
    he.mono fun _ hx => ⟨abs_of_nonneg hx.2.1,abs_of_nonneg (hx.2.1.trans hx.2.2.1)⟩
  obtain ⟨ht, ht'⟩ := integral_interpolate ha ha' (fun x => abs_nonneg (S x))
    (fun x => abs_nonneg (D x)) hs.abs hi.abs
  have hu : ∀ᵐ x ∂ν, J x ≤ A * interpolate a |S x| |D x| := by
    filter_upwards [he, heq] with x hx h'
    rw [h'.1,h'.2]
    exact hx.2.2.2
  have hI := (ht.const_mul A).mono_nonneg hj (he.mono fun _ hx => hx.1) hu
  have hh := integral_mono_ae hI (ht.const_mul A) hu
  rw [integral_const_mul] at hh
  rw [integral_congr_ae (show (fun x => |S x|) =ᵐ[ν] S from heq.mono fun _ hx => hx.2),
      integral_congr_ae (show (fun x => |D x|) =ᵐ[ν] D from heq.mono fun _ hx => hx.1)] at ht'
  exact ⟨hI,hi,hh.trans (mul_le_mul_of_nonneg_left ht' hA)⟩

/-- Conditional density data for the comparison. The dominating measure may
vary over the base, e.g. take the sum of the two conditional laws. -/
structure Pair (Ω : Type*) [MeasurableSpace Ω] where
  ref : Measure Ω
  a : ℝ
  V : Ω → ℝ
  R : Ω → ℝ
  b : Ω → ℝ
  η : Ω → ℝ
  ρ : Ω → ℝ
  f : Ω → ℝ
  g : Ω → ℝ
  M : ℝ
  N : ℝ

namespace Pair

variable (p : Pair Ω)

def cost := budget p.ref p.R p.f p.g
def discrepancy := distance p.ref p.f p.g
def varianceGap := distance p.ref (fun y => p.V y/p.M*p.f y) (fun y => p.V y/p.N*p.g y)
def fluxGap := ∫ y, fluxCost p.a p.V p.b p.η p.ρ p.f p.g p.M p.N y ∂p.ref

/-- Conditions on one section in time and price. -/
structure Valid (h β A : ℝ) : Prop where
  first : Fibre p.ref p.V p.R p.f p.M
  second : Fibre p.ref p.V p.R p.g p.N
  control : Bounds p.V p.R p.b p.η h β
  nonneg : 0 ≤ p.a
  upper : p.a ≤ A
  correlation : ∀ y, |p.ρ y| ≤ 1
  variance_measurable : Measurable p.V
  drift_measurable : Measurable p.b
  diffusion_measurable : Measurable p.η
  correlation_measurable : Measurable p.ρ

end Pair

/-- The four-flux estimate (54) for disintegrated laws. Typically the base
measure is dt Qₜ(dx) restricted to a measurable set of dates. -/
theorem integrated_flux_stability {A : ℝ} (p : X → Pair Ω)
    (hh : 1 < h) (hb : h < β) (hA : 1 ≤ A)
    (hv : ∀ᵐ x ∂ν, (p x).Valid h β A)
    (hc : Integrable (fun x => (p x).cost) ν)
    (hd : AEStronglyMeasurable (fun x => (p x).discrepancy) ν)
    (hj : AEStronglyMeasurable (fun x => (p x).fluxGap) ν) :
    Integrable (fun x => (p x).fluxGap) ν ∧
    Integrable (fun x => (p x).discrepancy) ν ∧
    (∫ x, (p x).fluxGap ∂ν) ≤ 5*A * interpolate (fluxExponent h β)
      (∫ x, (p x).cost ∂ν) (∫ x, (p x).discrepancy ∂ν) := by
  obtain ⟨hl,hu,hu',hu''⟩ := fluxExponent_bounds hh hb
  refine integrate_estimate hl ((hu.trans hu').trans_lt hu'') (by linarith) hj hd hc ?_
  filter_upwards [hv] with x hx
  obtain ⟨hd',hs,_⟩ := distance_bounds hx.control hx.first hx.second
  have he := fluxCost_stability hx.nonneg hx.upper hA hx.control hx.first hx.second
    hx.correlation hx.variance_measurable hx.drift_measurable hx.diffusion_measurable
    hx.correlation_measurable
  have ha := hx.nonneg
  exact ⟨integral_nonneg (fun y => by unfold fluxCost; positivity),hd',hs,he.2⟩

/-- The price-variance component alone admits the larger exponent 1 − 1/β
before multiplication by the bounded target variance. -/
theorem integrated_variance_stability {A : ℝ} (p : X → Pair Ω)
    (hh : 1 < h) (hb : h < β) (hv : ∀ᵐ x ∂ν, (p x).Valid h β A)
    (hc : Integrable (fun x => (p x).cost) ν)
    (hd : AEStronglyMeasurable (fun x => (p x).discrepancy) ν)
    (hj : AEStronglyMeasurable (fun x => (p x).varianceGap) ν) :
    Integrable (fun x => (p x).varianceGap) ν ∧
    Integrable (fun x => (p x).discrepancy) ν ∧
    (∫ x, (p x).varianceGap ∂ν) ≤ 2 * interpolate (1-1/β)
      (∫ x, (p x).cost ∂ν) (∫ x, (p x).discrepancy ∂ν) := by
  have hi := inv_exp (hh.trans hb)
  refine integrate_estimate (sub_pos.mpr hi.2) (by linarith) (by norm_num) hj hd hc ?_
  filter_upwards [hv] with x hx
  obtain ⟨hd',hs,_⟩ := distance_bounds hx.control hx.first hx.second
  exact ⟨integral_nonneg (fun _ => abs_nonneg _),hd',hs,
    normalized_variance_stability hx.control hx.first hx.second⟩
end Integration

end
end LSV.Calibration.Comparison
