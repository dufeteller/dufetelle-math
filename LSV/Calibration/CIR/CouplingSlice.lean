/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingTest

/-!
# An additive lower bound for the squared error and derivative costs
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open Layer (gamma shrink gamma_pos)
open Wave (base base_pos cut cut_range)
namespace Coupling
variable {ν δ a b d s r t x y p B K : ℝ}

variable (hν : ν ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)

variable (hd : small d) (hu : t ∈ dates d)

variable {g : Field}


def slope (g : Field) (z : Pt) := deriv (fun x => g (z.1,x)) z.2
def deviation (ν : ℝ) (g : Field) (z : Pt) := (coefficient ν z - g z)^2
def bill (ν d : ℝ) (g : Field) (z : Pt) :=
  deviation ν g z + 256*(d^3)^2 * slope g z^2
def signal (ν : ℝ) := contrast ν/16

theorem signal_pos (hν : ν ∈ Ioc (0:ℝ) 1) : 0 < signal ν :=
  div_pos (contrast_pos hν) (by norm_num)

include hd hu

theorem estimate (ν x : ℝ) (g : Field) :
    2*signal ν * ((coefficient ν (t,x)-g (t,x))*sine t x -
      slope g (t,x)*primitive d t x) ≤ 2*signal ν^2 + bill ν d g (t,x) := by
  have he := sq_le_sq.mpr (show |sine t x| ≤ |(1:ℝ)| by rw [abs_one]; exact abs_sin_le_one _)
  have hh := sq_le_sq.mpr ((primitive_bound hd hu x).trans (le_abs_self _))
  have hl := mul_le_mul_of_nonneg_left he (sq_nonneg (signal ν))
  have hp := mul_le_mul_of_nonneg_left hh (sq_nonneg (slope g (t,x)))
  unfold bill deviation
  linarith only [hl,hp,sq_nonneg (signal ν*sine t x-(coefficient ν (t,x)-g (t,x))),
    sq_nonneg (signal ν+slope g (t,x)*primitive d t x)]

include hν

theorem slice_lower (hs : 8*drift ν*d^2 ≤ contrast ν)
    (hg : AbsolutelyContinuousOnInterval (fun x => g (t,x)) (-1) 1)
    (hi : IntegrableOn (fun x => bill ν d g (t,x)) (segment d)) :
    4*signal ν^2*d^2 ≤ ∫ x in segment d, bill ν d g (t,x) := by
  let G := fun x => g (t,x)
  let C := fun x => coefficient ν (t,x)
  have hc : Continuous C := coefficient_cont hν (time_mem (active_dates hd hu).1)
  have hg' : ContinuousOn G (segment d) := by
    have hh := (ac_segment hd hg).continuousOn
    rwa [uIcc_of_le (segment_order d)] at hh
  have hk : IsCompact (segment d) := isCompact_Icc
  have hf : IntegrableOn (fun x => C x*sine t x) (segment d) :=
    (hc.mul (sine_cont _)).continuousOn.integrableOn_compact hk
  have hj : IntegrableOn (fun x => G x*sine t x) (segment d) :=
    (hg'.mul (sine_cont _).continuousOn).integrableOn_compact hk
  have hb : IntegrableOn (fun x => (C x-G x)*sine t x) (segment d) := by
    simp_rw [sub_mul]
    exact hf.sub hj
  obtain ⟨hl,he⟩ := ac_pair (g := G) hd hg t
  have : IsFiniteMeasure (volume.restrict (segment d)) := by unfold segment; infer_instance
  let L := signal ν
  have hh := integral_mono ((hb.sub hl).const_mul (2*L))
    ((integrable_const (2*L^2)).add hi) (fun x => estimate hd hu ν x g)
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  rw [integral_const_mul,integral_sub hb hl,sub_eq_add_neg,← he,integral_add (integrable_const _) hi,
    setIntegral_const,segment_length,smul_eq_mul] at hh
  simp_rw [sub_mul] at hh
  rw [integral_sub hf hj,sub_add_cancel] at hh
  have hn := mul_le_mul_of_nonneg_left (signal_average hν hd hu hs)
    (show 0 ≤ 2*L from mul_nonneg (by norm_num) (signal_pos hν).le)
  unfold C L signal at *
  linarith only [hn,hh]

end Coupling

end
end LSV.Calibration.CIR
