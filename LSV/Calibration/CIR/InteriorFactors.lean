/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorComponents

/-!
# Uniform bounds on the factors of the regularized fields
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
variable {P : Parameters} {D : Market} {a s X Y : ℝ}

namespace Window
variable (W : Window P R)

variable (J : Dynamics D) (n : ℕ) {p : Point} {z : Cell}


theorem kernel_reg : Regular (bump n) :=
  ⟨entropyScalarKernel_smooth n,entropyScalarKernel_compact n⟩

theorem de : Uniform (e n) :=
  Dom.translate (measurable_fst.comp measurable_snd) continuous_fst (rise_smooth n).continuous
    ⟨3,fun x => by
      have hh := rise_range n x
      rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hh.1)]
      exact hh.2⟩

theorem dk : Uniform (k n) :=
  Dom.translate (measurable_fst.comp measurable_snd) continuous_fst
    (kernel_reg n).1.continuous (kernel_reg n).bound
theorem dk₁ : Uniform (k₁ n) :=
  Dom.translate (measurable_fst.comp measurable_snd) continuous_fst
    (kernel_reg n).slope.1.continuous (kernel_reg n).slope.bound

theorem ms (P : Parameters) : Measurable (fun p : Point => coordinate P p.2.2) :=
  (coord_cont P).measurable.comp (measurable_snd.comp measurable_snd)

theorem dj (P : Parameters) : Uniform (j P n) :=
  Dom.translate (ms P) continuous_snd (kernel_reg n).1.continuous (kernel_reg n).bound
theorem dj₁ (P : Parameters) : Uniform (j₁ P n) :=
  Dom.translate (ms P) continuous_snd (kernel_reg n).slope.1.continuous (kernel_reg n).slope.bound
theorem dj₂ (P : Parameters) : Uniform (j₂ P n) :=
  Dom.translate (ms P) continuous_snd (kernel_reg n).slope.slope.1.continuous
    (kernel_reg n).slope.slope.bound

theorem reg_dom {d : Point → ℝ} (hd : Measurable d) (hu : Regular u) :
    Uniform (fun p _ => u (d p)) := by
  obtain ⟨C,hC⟩ := hu.bound
  exact Dom.fixed (hu.1.continuous.measurable.comp hd) ⟨C,fun _ => hC _⟩

theorem dξ : Uniform (fun p _ => W.ξ p) :=
  reg_dom (measurable_fst.comp measurable_snd) W.f.reg
theorem dξ₁ : Uniform (fun p _ => W.ξ₁ p) :=
  reg_dom (measurable_fst.comp measurable_snd) W.f.reg.slope
theorem dξ₂ : Uniform (fun p _ => W.ξ₂ p) :=
  reg_dom (measurable_fst.comp measurable_snd) W.f.reg.slope.slope
theorem dη : Uniform (fun p _ => W.η p) := reg_dom (ms P) W.h.reg
theorem dη₁ : Uniform (fun p _ => W.η₁ p) := reg_dom (ms P) W.h.reg.slope
theorem dη₂ : Uniform (fun p _ => W.η₂ p) := reg_dom (ms P) W.h.reg.slope.slope
theorem dw : Uniform (fun p : Point => fun _ : Cell => W.weight p.2) := W.dξ.mul W.dη
theorem db : Uniform (fun p _ => W.b p.2.2) := by
  obtain ⟨K,hK⟩ := W.bound
  exact Dom.fixed (W.meas.comp (measurable_snd.comp measurable_snd)) ⟨K,fun _ => hK _⟩

theorem dbase : Dom J.r (fun p _ => W.base p) := J.time.mul W.dw

theorem dtilt : Dom J.r (fun p _ => W.tilt J p) :=
  ((J.time.mul W.dξ).mul ((W.db.mul W.dη).add W.dη₁)).add
    ((J.mixed.mul W.dξ₁).mul W.dη)

theorem dlow : Dom J.m (fun p _ => W.low J p) :=
  (((((Dom.const 2).mul W.dw).lift J.one).add
    ((J.vol.mul (W.dξ₂.sub W.dξ₁)).mul W.dη).relax).add
      ((J.time.mul W.dξ).mul ((((Dom.const 2).mul W.db).mul W.dη₁).add W.dη₂)).relax).add
        (((J.mixed.mul W.dξ₁).mul W.dη₁).left (Dom.const 2)).relax

theorem dhigh : Dom J.r (fun p _ => W.high J p) :=
  ((J.vol.mul (((Dom.const 2).mul W.dξ₁).sub W.dξ)).mul W.dη).add
    (((J.mixed.mul W.dξ).mul W.dη₁).left (Dom.const 2))

end Window

end InteriorDensity


end
end LSV.Calibration.CIR
