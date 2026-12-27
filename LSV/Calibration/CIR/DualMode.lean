/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualProfile

/-!
# Building a finite spatial mode for the adjoint divergence equation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Dual

variable {a b v w : ℝ → ℝ} {k x y : ℝ}

variable {F G : Field} {n : ℤ}


def source (b : Line) (k : ℝ) : Field := fun z => b z.1*cos (k*z.2)

theorem cos_bdd (k : ℝ) : Bdd (fun z => cos (k*z.2)) :=
  ⟨by fun_prop,1,zero_le_one,fun z => abs_cos_le_one _⟩

theorem sin_bdd (k : ℝ) : Bdd (fun z => sin (k*z.2)) :=
  ⟨by fun_prop,1,zero_le_one,fun z => abs_sin_le_one _⟩

theorem line_int (ha : Bdd (frozen a)) : IntegrableOn a (time 1) := by
  let : IsFiniteMeasure (volume.restrict (time 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  exact ha.integrable (p := fun s => (s,0)) (by fun_prop)

theorem mode (ha : Bdd (frozen a)) (hb : Bdd (frozen b))
    (h₀ : ∀ t < -(1/16:ℝ), b t = 0) (n : ℤ) :
    ∃ U : Flow, Profile a U (source b (n*(4*π))) := by
  let k := (n:ℝ)*(4*π)
  obtain ⟨w,hw,hb',hs,ht⟩ := solve ((line_int ha).const_mul (k^2))
    ((line_int hb).const_mul (-k))
  let v (t : ℝ) := a t * (k*w t) + b t
  have hv : Bdd (frozen v) := bounded_add (ha.mul ((Bdd.const k).mul hb')) hb
  let U : Flow := {
    u := fun z => w z.1 * sin (k*z.2)
    g := fun z => k*w z.1 * cos (k*z.2)
    v := fun z => v z.1 * cos (k*z.2)
    p := fun z => (-k)*v z.1 * sin (k*z.2)
    bu := hb'.mul (sin_bdd k)
    bg := ((Bdd.const k).mul hb').mul (cos_bdd k)
    bv := hv.mul (cos_bdd k)
    bp := ((Bdd.const (-k)).mul hv).mul (sin_bdd k)
    cg := (continuous_const.mul (hw.comp continuous_fst)).mul
      (continuous_cos.comp (continuous_const.mul continuous_snd))
    cp := fun t => (continuous_const (y := -k*v t)).mul
      (continuous_sin.comp ((continuous_const (y := k)).mul continuous_id))
    dx := fun t x => by
      convert (((hasDerivAt_id' x).const_mul k).sin.const_mul (w t)) using 1
      ring
    dv := fun t x => by
      convert (((hasDerivAt_id' x).const_mul k).cos.const_mul (v t)) using 1
      ring
    dt := fun s h₁ t h₂ x => by
      rw [← sub_mul,ht s h₁ t h₂,← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro u _
      unfold v
      ring }
  have hw₀ (t : ℝ) (ht : t ∈ time 1) (he : t < -(1/16:ℝ)) : w t = 0 := by
    refine hs t ht fun s hu => ?_
    rw [h₀ _ (hu.2.trans_lt he),mul_zero]
  have hk (x : ℝ) : k * (x+1/2) = k*x + n*(2*π) := by unfold k; ring
  change ∃ U : Flow, Profile a U (source b k)
  refine ⟨U,hb.mul (cos_bdd k),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t _ x; dsimp only [U,v,source]; ring
  · intro t hh h x; simp [U,hw₀ t hh h]
  · intro t hh h x; simp [U,hw₀ t hh h]
  · intro t _ h x; simp [source,h₀ _ h]
  · intro t; simp [U]
  · intro t
    change w t * sin (k*(1/4)) = 0
    rw [show k*(1/4) = n*π by unfold k; ring,sin_int_mul_pi,mul_zero]
  · intro t x; simp [U]
  · intro t x; simp [U]
  · intro t x; simp [source]
  · intro t x; simp only [U,hk,sin_add_int_mul_two_pi]
  · intro t x; simp only [U,hk,cos_add_int_mul_two_pi]
  · intro t x; simp only [source,hk,cos_add_int_mul_two_pi]

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
