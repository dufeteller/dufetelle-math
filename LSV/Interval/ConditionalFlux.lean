/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.GalerkinFamily
import LSV.Interval.NormalizedTests

/-!
# Parameter variation of the three conditional flux densities

There are two normalized densities and one geometric mean. The log of
the variance multiplier cancels when comparing parameters at fixed time
and price. The estimates are uniform over all parameters and prices.
-/

open MeasureTheory Set Real
open scoped BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

inductive FluxKind where
  | physical
  | calibrated
  | mixed

variable {d : Model} {P : Potential d} {D : Directions d}

namespace Fibre
variable (f : Fibre P)

def v (x y : ℝ) := f.u y * d.weight f.t x f.law y

def flux (x : ℝ) : FluxKind → ℝ → ℝ
  | .physical => f.u
  | .calibrated => f.v x
  | .mixed => geometric f.u (f.v x)

theorem unit_u : UnitDensity d.factor f.u :=
  ⟨f.integrable_u,ae_of_all _ f.u_pos,f.mass⟩

theorem unit_v (B : Bounds P D) (x : ℝ) : UnitDensity d.factor (f.v x) := by
  obtain ⟨hi,hp,h⟩ := f.calibrated B x
  rw [f.average] at h
  refine ⟨f.integrable_mul (hi.div_const _),?_,h⟩
  filter_upwards [d.ae_factor] with y hy
  exact mul_pos (f.u_pos _) (div_pos (d.V_pos _ f.ht _ _ hy) hp)

theorem log_v (B : Bounds P D) (x : ℝ) {y : ℝ} (hy : y ∈ d.I) :
    log (f.v x y) = log (f.u y) + log (d.V (f.t,x,y)) - log (d.mean f.t x f.law) := by
  have hp := (f.calibrated B x).2.1
  have hv : 0 < d.fibre f.t x y := d.V_pos _ f.ht _ _ hy
  rw [v,Model.weight,log_mul (f.u_pos _).ne' (div_pos hv hp).ne',
    log_div hv.ne' hp.ne',← add_sub_assoc]
  rfl

theorem subdensity (B : Bounds P D) (x : ℝ) (j : FluxKind) :
    SubDensity d.factor (f.flux x j) := by
  cases j with
  | physical => exact f.unit_u.subdensity
  | calibrated => exact (f.unit_v B x).subdensity
  | mixed => exact f.unit_u.geometric_subdensity (f.unit_v B x)

theorem flux_displacement (B : Bounds P D) (g : Fibre P) (x : ℝ)
    (ht : f.t = g.t) (ha : f.a = g.a) {K : ℝ} (hK : ∀ y ∈ d.I, |f.z y - g.z y| ≤ K)
    (j : FluxKind) :
    ∀ᵐ y ∂d.factor, |log (f.flux x j y) - log (g.flux x j y)| ≤ 2*K := by
  have hu : ∀ᵐ y ∂d.factor, |log (f.u y) - log (g.u y)| ≤ 2*K := by
    apply f.unit_u.log_displacement g.unit_u (log g.Z - log f.Z)
    filter_upwards [d.ae_factor] with y hy
    rw [f.log_u, g.log_u, ht,ha]
    convert hK _ hy using 2
    ring
  have hv : ∀ᵐ y ∂d.factor, |log (f.v x y) - log (g.v x y)| ≤ 2*K := by
    apply (f.unit_v B x).log_displacement (g.unit_v B x)
      (log g.Z - log f.Z + log (d.mean g.t x g.law) - log (d.mean f.t x f.law))
    filter_upwards [d.ae_factor] with y hy
    rw [f.log_v B x hy,g.log_v B x hy,f.log_u,g.log_u,ht,ha]
    convert hK _ hy using 2
    ring
  cases j with
  | physical => exact hu
  | calibrated => exact hv
  | mixed =>
    exact geometric_log_displacement f.unit_u (f.unit_v B x) g.unit_u (g.unit_v B x) hu hv

end Fibre

namespace Family
variable {ι : Type*} [Fintype ι] (A : Family P ι)

theorem z_displacement (θ ψ : ι → ℝ) (x y : ℝ) :
    |A.z θ x y - A.z ψ x y| ≤ A.bound 1 * ‖θ - ψ‖ := by
  have h := A.z_bound (θ := θ - ψ) le_rfl x y
  have he : A.z (θ - ψ) x y = A.z θ x y - A.z ψ x y := by
    simp only [z,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,sub_div]
  rw [he] at h
  apply h.trans_eq
  simp only [bound,one_mul,← Finset.mul_sum]
  ring

theorem flux_lipschitz (B : Bounds P D) (θ ψ : ι → ℝ) (x : ℝ) (j : FluxKind)
    {k : ℝ → ℝ} (hk : Measurable k) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y ∈ d.I, ‖k y‖ ≤ C) :
    ‖(∫ y, k y * (A.fibre θ x).flux x j y ∂d.factor) -
      (∫ y, k y * (A.fibre ψ x).flux x j y ∂d.factor)‖ ≤
        4 * C * A.bound 1 * ‖θ - ψ‖ := by
  have hd := (A.fibre θ x).flux_displacement B (A.fibre ψ x) x rfl rfl
    (fun y _ => A.z_displacement θ ψ x y) j
  have h₀ : 0 ≤ A.bound 1 := by
    have := A.scale_pos
    unfold bound
    positivity
  have he := ((A.fibre θ x).subdensity B x j).test_difference
    ((A.fibre ψ x).subdensity B x j) (by positivity) hd hk hC (d.ae_factor.mono hb)
  exact he.trans_eq (by ring)

end Family
end
end LSV.Interval
