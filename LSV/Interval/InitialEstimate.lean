/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.DualEnergy

/-!
# Direct initial estimate without smoothing the initial factor

In the dual functional, the loss from replacing a test vector v by the
values of the tests at (x,y) is paid by ε‖θ‖²/2. A lower bound on the
partition integral over any small interior interval then controls all θ
simultaneously. The interval can be chosen separately at each initial
point and need not be a measurable selection.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]

theorem square_penalty {ε : ℝ} (hε : 0 < ε) (v w θ : ℝ) :
    θ * v - ε / 2 * θ^2 - θ * w ≤ (v - w)^2 / (2 * ε) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (v - w - ε*θ)]

namespace Family
variable (A : Family P ι)

def trial (ε : ℝ) (θ v : ι → ℝ) (x : ℝ) :=
  (∑ i, θ i * v i) - ε / 2 * (∑ i, (θ i)^2) - A.psi θ x

def loss (ε : ℝ) (v : ι → ℝ) (x y : ℝ) :=
  A.L * P.U (A.t,y) + ∑ i, (v i - A.test i (x,y))^2 / (2*ε)

theorem loss_bound {ε : ℝ} (hε : 0 < ε) (v θ : ι → ℝ) (x y : ℝ) :
    (∑ i, θ i * v i) - ε / 2 * (∑ i, (θ i)^2) - A.loss ε v x y ≤
      A.scale * (A.fibre θ x).exponent y := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => square_penalty hε (v i) (A.test i (x,y)) (θ i))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  have he : A.scale * (A.fibre θ x).exponent y =
      (∑ i, θ i * A.test i (x,y)) - A.L * P.U (A.t,y) := by
    change A.scale * ((∑ i, θ i * A.test i (x,y)) / A.scale -
      A.L / A.scale * P.U (A.t,y)) = _
    rw [mul_sub, ← mul_assoc A.scale (A.L/A.scale),
      mul_div_cancel₀ _ A.scale_pos.ne',mul_div_cancel₀ _ A.scale_pos.ne']
  rw [he,loss]
  linarith

/-- Small intervals may approach either endpoint. The only price paid
for their length is the scale times a logarithm. -/
theorem trial_interval {ε : ℝ} (hε : 0 < ε) (v θ : ι → ℝ) (x : ℝ)
    {l r C : ℝ} (hlr : l < r) (hI : Ioo l r ⊆ d.I)
    (hl : ∀ y ∈ Ioo l r, A.loss ε v x y ≤ C) :
    A.trial ε θ v x ≤ C - A.scale * log (r-l) := by
  let f := A.fibre θ x
  let c := ((∑ i, θ i * v i) - ε / 2 * (∑ i, (θ i)^2) - C) / A.scale
  have hm : volume.restrict (Ioo l r) ≤ d.factor := Measure.restrict_mono_set _ hI
  have he : ∀ᵐ y ∂volume.restrict (Ioo l r), exp c ≤ exp (f.exponent y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    apply exp_le_exp.mpr
    apply (div_le_iff₀ A.scale_pos).mpr
    rw [mul_comm _ A.scale]
    exact (sub_le_sub_left (hl y hy) _).trans (A.loss_bound hε v θ x y)
  have hc : IntegrableOn (fun _ : ℝ => exp c) (Ioo l r) volume :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hz : (r-l) * exp c ≤ f.Z := by
    have hh := integral_mono_ae hc (f.integrable_exp.mono_measure hm) he
    rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_pos.mpr hlr).le,
      smul_eq_mul] at hh
    exact hh.trans (integral_mono_measure hm (ae_of_all _ fun _ => (exp_pos _).le)
      f.integrable_exp)
  have hlog := log_le_log (mul_pos (sub_pos.mpr hlr) (exp_pos _)) hz
  rw [log_mul (sub_pos.mpr hlr).ne' (exp_pos _).ne',log_exp] at hlog
  have hscale := mul_le_mul_of_nonneg_left hlog A.scale_pos.le
  rw [mul_add,show A.scale * c = _ from mul_div_cancel₀ _ A.scale_pos.ne'] at hscale
  change _ - _ - A.scale * log f.Z ≤ _
  linarith

end Family
end
end LSV.Interval
