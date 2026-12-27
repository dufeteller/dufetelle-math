/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorCover

/-!
# Domination of mollified fields by a single integrable weight
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open Tensor (Regular)
open FirstMoment.Young (coordinate view)
variable {P : Parameters} {D : Market} {n : ℕ} {a s X Y : ℝ}

open ProbabilityTheory
variable {m : Point → ℝ} {F G : Point → Cell → ℝ} {Q : Kernel ℝ Cell} [IsMarkovKernel Q]


structure Dom (m : Point → ℝ) (F : Point → Cell → ℝ) : Prop where
  meas : Measurable (Function.uncurry F)
  cont : ∀ p, Continuous (F p)
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ p z, ‖F p z‖ ≤ K*m p

abbrev Uniform := Dom (fun _ => 1)

namespace Dom

theorem scalar {f : Point → ℝ} (hf : Measurable f) (h : ∀ p, ‖f p‖ ≤ m p) :
    Dom m (fun p _ => f p) :=
  ⟨hf.comp measurable_fst,fun _ => continuous_const,1,zero_le_one,fun p _ => by
    simpa only [one_mul] using h p⟩

theorem fixed {f : Point → ℝ} (hf : Measurable f) (h : ∃ K, ∀ p, ‖f p‖ ≤ K) :
    Uniform (fun p _ => f p) := by
  obtain ⟨K,hK⟩ := h
  exact ⟨hf.comp measurable_fst,fun _ => continuous_const,K,
    (norm_nonneg _).trans (hK 0),fun p _ => by simpa using hK p⟩

theorem const (a : ℝ) : Uniform (fun _ _ => a) :=
  fixed measurable_const ⟨‖a‖,fun _ => le_rfl⟩

theorem add (h : Dom m F) (k : Dom m G) : Dom m (fun p z => F p z + G p z) := by
  obtain ⟨A,ha,hA⟩ := h.bound
  obtain ⟨B,hb,hB⟩ := k.bound
  refine ⟨h.meas.add k.meas,fun p => (h.cont p).add (k.cont p),
    A+B,add_nonneg ha hb,fun p z => ?_⟩
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add (hA ..) (hB ..))

theorem neg (h : Dom m F) : Dom m (fun p z => -F p z) := by
  obtain ⟨A,ha,hA⟩ := h.bound
  refine ⟨h.meas.neg,fun p => (h.cont p).neg,A,ha,fun p z => ?_⟩
  rw [norm_neg]
  exact hA ..

theorem sub (h : Dom m F) (k : Dom m G) : Dom m (fun p z => F p z - G p z) :=
  h.add k.neg

theorem abs (h : Dom m F) : Dom m (fun p z => |F p z|) := by
  obtain ⟨A,ha,hA⟩ := h.bound
  refine ⟨continuous_abs.measurable.comp h.meas,fun p => (h.cont p).abs,A,ha,fun p z => ?_⟩
  simpa only [Real.norm_eq_abs,abs_abs] using hA p z

theorem mul (h : Dom m F) (k : Uniform G) : Dom m (fun p z => F p z * G p z) := by
  obtain ⟨A,ha,hA⟩ := h.bound
  obtain ⟨B,hb,hB⟩ := k.bound
  refine ⟨h.meas.mul k.meas,fun p => (h.cont p).mul (k.cont p),
    A*B,mul_nonneg ha hb,fun p z => ?_⟩
  rw [norm_mul,mul_right_comm]
  exact mul_le_mul (hA ..) ((hB p z).trans_eq (mul_one _)) (norm_nonneg _)
    ((norm_nonneg _).trans (hA p z))

theorem left (h : Dom m F) (k : Uniform G) : Dom m (fun p z => G p z * F p z) := by
  simpa only [mul_comm] using h.mul k

theorem lift (h : Uniform F) (hm : ∀ p, 1 ≤ m p) : Dom m F := by
  obtain ⟨A,ha,hA⟩ := h.bound
  exact ⟨h.meas,h.cont,A,ha,fun p z => (hA ..).trans (mul_le_mul_of_nonneg_left (hm p) ha)⟩

theorem translate {r : Point → ℝ} {k : Cell → ℝ}
    (hr : Measurable r) (hk : Continuous k) (hu : Continuous u) (hb : ∃ K, ∀ x, ‖u x‖ ≤ K) :
    Uniform (fun p z => u (r p-k z)) := by
  obtain ⟨C,hC⟩ := hb
  exact ⟨hu.measurable.comp ((hr.comp measurable_fst).sub (hk.measurable.comp measurable_snd)),
    fun p => hu.comp (continuous_const.sub hk),C,(norm_nonneg _).trans (hC 0),
    fun _ _ => (hC _).trans_eq (mul_one _).symm⟩

end Dom

end InteriorDensity


end
end LSV.Calibration.CIR
