/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarFrozenVarianceTime
import LSV.ScalarSDEPathFields

/-!
# Local energy notation for scalar divergence equations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


abbrev Field := ℝ × ℝ → ℝ

structure Bdd (f : Field) : Prop where
  meas : Measurable f
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |f z| ≤ M

def time (r : ℝ) := Icc (-r) 0
def space (r : ℝ) := Icc (-r) r
def box (r : ℝ) := time r ×ˢ space r
def energy (r : ℝ) (f : Field) := ∫ z in box r, (f z)^2
def shift (h : ℝ) (f : Field) : Field := fun z => f (z.1,z.2+h)
def cut (h : ℝ) (f : Field) : Field := fun z => f z - shift h f z
def centered (b : ℝ) (f : Field) : Field := fun z => f z - b

variable {f g : Field} {r R : ℝ}

theorem box_compact (r : ℝ) : IsCompact (box r) := isCompact_Icc.prod isCompact_Icc
theorem box_mono (h : r ≤ R) : box r ⊆ box R :=
  prod_mono (Icc_subset_Icc_left (neg_le_neg h)) (Icc_subset_Icc (neg_le_neg h) h)
theorem energy_nonneg (r : ℝ) (f : Field) : 0 ≤ energy r f :=
  integral_nonneg fun _ => sq_nonneg _

namespace Bdd

theorem const (b : ℝ) : Bdd (fun _ => b) := ⟨measurable_const, |b|,abs_nonneg _,fun _ => le_rfl⟩

theorem sub (hf : Bdd f) (hg : Bdd g) : Bdd (fun z => f z - g z) := by
  obtain ⟨M,hM,hm⟩ := hf.bound
  obtain ⟨N,hN,hn⟩ := hg.bound
  exact ⟨hf.meas.sub hg.meas,M+N,by positivity,fun z =>
    (abs_sub _ _).trans (add_le_add (hm z) (hn z))⟩

theorem mul (hf : Bdd f) (hg : Bdd g) : Bdd (fun z => f z * g z) := by
  obtain ⟨M,hM,hm⟩ := hf.bound
  obtain ⟨N,hN,hn⟩ := hg.bound
  refine ⟨hf.meas.mul hg.meas,M*N,by positivity,fun z => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hm z) (hn z) (abs_nonneg _) hM

theorem sq (hf : Bdd f) : Bdd (fun z => (f z)^2) := by
  simpa only [pow_two] using hf.mul hf

theorem center (hf : Bdd f) (b : ℝ) : Bdd (centered b f) := hf.sub (const b)

theorem comp (hf : Bdd f) {p : ℝ × ℝ → ℝ × ℝ} (hp : Measurable p) : Bdd (fun z => f (p z)) := by
  obtain ⟨M,hM,hm⟩ := hf.bound
  exact ⟨hf.meas.comp hp,M,hM,fun _ => hm _⟩

theorem translate (hf : Bdd f) (h : ℝ) : Bdd (shift h f) :=
  hf.comp (p := fun z => (z.1,z.2+h)) (by fun_prop)

theorem diff (hf : Bdd f) (h : ℝ) : Bdd (cut h f) := hf.sub (hf.translate h)

theorem integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (hf : Bdd f) {p : α → ℝ × ℝ} (hp : Measurable p) :
    Integrable (fun z => f (p z)) μ := by
  obtain ⟨M,_,hm⟩ := hf.bound
  exact (integrable_const M).mono' (hf.meas.comp hp).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; apply hm)

theorem on_box (hf : Bdd f) (r : ℝ) : IntegrableOn f (box r) := by
  have : IsFiniteMeasure (volume.restrict (box r)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (box_compact r).measure_lt_top⟩
  exact hf.integrable measurable_id

theorem energy_mono (hf : Bdd f) (h : r ≤ R) : energy r f ≤ energy R f :=
  setIntegral_mono_set (hf.sq.on_box R) (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ => fun hz => box_mono h hz)

theorem vertical (hf : Bdd f) (x a b : ℝ) :
    IntervalIntegrable (fun t => f (t,x)) volume a b :=
  by rw [intervalIntegrable_iff, uIoc]; exact (hf.integrable (measurable_id.prodMk measurable_const))

end Bdd

/-- Smoothness in space and only absolute continuity in time. The flux
is kept independent of its decomposition into diffusion and forcing. -/
structure Flow where
  u : Field
  g : Field
  v : Field
  p : Field
  bu : Bdd u
  bg : Bdd g
  bv : Bdd v
  bp : Bdd p
  cg : Continuous g
  cp : ∀ t, Continuous (fun x => p (t,x))
  dx : ∀ t x, HasDerivAt (fun y => u (t,y)) (g (t,x)) x
  dv : ∀ t x, HasDerivAt (fun y => v (t,y)) (p (t,x)) x
  dt : ∀ a ∈ time 1, ∀ b ∈ time 1, ∀ x, u (b,x) - u (a,x) = ∫ s in a..b, p (s,x)

end
end LSV.Calibration.V5.Parabolic
