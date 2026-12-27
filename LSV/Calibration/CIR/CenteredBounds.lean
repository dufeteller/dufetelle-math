/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationLimit

/-!
# Bounded deviations of the projected observables and their density weights
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)

variable {g : Sample → ℝ} {w : ℝ × ℝ → ℝ}

open FirstMoment.Projection (timesId timesId_regular multiplier mixed)
variable {f : ℝ → ℝ}

open Tensor (Regular)
open Compensation (Site times past)
open FirstMoment.Projection (v reaction reaction_regular)
variable {u : ℝ → ℝ} {a : ℝ}


structure Uniform (T : ℝ) (g : ℕ → Site → ℝ) : Prop where
  meas : ∀ n, Measurable (g n)
  bound : ∃ K : ℝ, ∀ n z, z.1 ∈ Ioc 0 T → ‖g n z‖ ≤ K

variable {T : ℝ} {d e : ℕ → Site → ℝ}

theorem Uniform.sub (hd : Uniform T d) (he : Uniform T e) :
    Uniform T (fun n z => d n z - e n z) := by
  obtain ⟨A,hA⟩ := hd.bound
  obtain ⟨B,hB⟩ := he.bound
  exact ⟨fun n => (hd.meas n).sub (he.meas n),A+B,fun n z hz =>
    (norm_sub_le ..).trans (add_le_add (hA n z hz) (hB n z hz))⟩

theorem Uniform.mul (hd : Uniform T d) (he : Uniform T e) :
    Uniform T (fun n z => d n z * e n z) := by
  obtain ⟨A,hA⟩ := hd.bound
  obtain ⟨B,hB⟩ := he.bound
  refine ⟨fun n => (hd.meas n).mul (he.meas n),A*B,fun n z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hA n z hz) (hB n z hz) (norm_nonneg _)
    ((norm_nonneg _).trans (hA n z hz))

def centered (g : Sample → ℝ) (n : ℕ) (z : Site) :=
  g (L.observation n z) - L.average g z

theorem centered_bound (hm : Measurable g) (hb : ∀ a, ‖g a‖ ≤ C) :
    Uniform D.T (L.centered g) :=
  ⟨fun n => (hm.comp (F (L.σ n)).sample_meas).sub (L.average_meas hm),
    C+C,fun _ z _ => (norm_sub_le ..).trans (add_le_add (hb _) (L.average_bound hb z))⟩

theorem centered_R (hf : Regular f) : Uniform D.T (L.centered (R f)) := by
  obtain ⟨A,hA⟩ := hf.bound
  exact L.centered_bound (R_meas hf.1.continuous.measurable) (R_bound hA)

theorem centered_S (hf : Regular f) : Uniform D.T (L.centered (S f)) := by
  obtain ⟨A,hA⟩ := hf.bound
  exact L.centered_bound (S_meas hf.1.continuous.measurable) (S_bound hA)

theorem constant_v (D : Market) : Uniform D.T (fun _ => v D) :=
  ⟨fun _ => Projection.v_meas D,_,fun _ _ hz => Projection.v_bound D (Ioc_subset_Icc_self hz)⟩

def diffusion (f : ℝ → ℝ) (n : ℕ) (z : Site) := v D z * L.centered (S f) n z

def drift (f : ℝ → ℝ) (n : ℕ) (z : Site) :=
  Projection.b D P z * L.centered (mixed (deriv f)) n z - L.diffusion f n z

theorem diffusion_bound (hf : Regular f) : Uniform D.T (L.diffusion f) :=
  (constant_v D).mul (L.centered_S hf)

theorem drift_bound (hf : Regular f) : Uniform D.T (L.drift f) := by
  obtain ⟨C,hC⟩ := Projection.mixed_bound hf.slope
  have hb : Uniform D.T (fun _ => Projection.b D P) :=
    ⟨fun _ => Projection.b_meas D P,_,fun _ _ hz =>
      Projection.b_bound D P (Ioc_subset_Icc_self hz)⟩
  exact (hb.mul (L.centered_bound (Projection.mixed_meas hf.slope.1.continuous.measurable)
    hC)).sub (L.diffusion_bound hf)

variable (F)

abbrev price := (F 0).F.q.q

def weight (d : ℕ → Site → ℝ) (n : ℕ) (z : Site) := price F z * d n z

theorem Uniform.weight_meas (hd : Uniform D.T d) (n : ℕ) : Measurable (weight F d n) :=
  (F 0).F.q.measurable.mul (hd.meas n)

theorem Uniform.integrable (hd : Uniform D.T d) (n : ℕ) :
    Integrable (weight F d n) (Fisher.plane D.T) := by
  obtain ⟨A,hA⟩ := hd.bound
  rw [← Sequence.base_plane D P]
  exact ((F 0).transfer (d n)).1.mp (Integrable.of_bound (hd.meas n).aestronglyMeasurable
    A (Step.dates.mono (hA n)))

theorem in_plane : ∀ᵐ z ∂Fisher.plane T, z.1 ∈ Ioc 0 T :=
  Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ t ∂times T, t ∈ Ioc 0 T from
    ae_restrict_mem measurableSet_Ioc)

theorem price_estimate (ha : 0 < a) : ∃ A : ℝ, 0 < A ∧ ∀ z : Site, z.1 ∈ Ioc 0 D.T →
    a ≤ z.1 → ‖price F z‖ ≤ A := by
  obtain ⟨A,hA,hB⟩ := (F 0).F.q.bound
  refine ⟨A/√a,by positivity,fun z hz h => ?_⟩
  rw [Real.norm_of_nonneg ((F 0).F.q.positive _ hz z.2).le]
  exact (hB _ hz z.2).trans (div_le_div_of_nonneg_left hA.le (by positivity)
    (Real.sqrt_le_sqrt h))

theorem Uniform.local_bound (hd : Uniform D.T d) (ha : 0 < a) :
    Compensation.OnStrip D.T a (weight F d) := by
  obtain ⟨A,hA,hB⟩ := price_estimate F ha
  obtain ⟨K,hK⟩ := hd.bound
  refine ⟨A*K,fun n => in_plane.mono fun z hz h => ?_⟩
  rw [weight,norm_mul]
  exact mul_le_mul (hB z hz h) (hK n z hz) (norm_nonneg _) hA.le

end Young

end FirstMoment

end
end LSV.Calibration.CIR
