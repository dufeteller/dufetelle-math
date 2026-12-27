/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ExponentialFamily

/-!
# Fibre entropy and initial comparison

The elementary inequality e^s ≥ 1+s yields both the comparison at
projection and a uniform coercive bound. No logarithmic integrability of
the price density is used. Densities used for comparison may vanish.
-/

open MeasureTheory Set Real
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

/-- The zero-density case is included. -/
theorem entropy_tangent {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    r - exp s ≤ r * log r - r * s := by
  rcases hr.eq_or_lt with h | h
  · rw [← h]
    linarith [exp_pos s]
  have hb := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s - log r)) hr
  rw [exp_sub, exp_log h, div_mul_cancel₀ _ h.ne'] at hb
  linarith

variable {d : Model} {P : Potential d}

namespace Fibre

variable (f : Fibre P)

def entropy : ℝ := ∫ y, log (f.u y) ∂f.law

def cost : ℝ := ∫ y, P.U (f.t,y) ∂f.law

theorem dual_identity :
    f.entropy + f.a * f.cost = (∫ y, f.z y ∂f.law) - log f.Z := by
  unfold entropy cost
  simp_rw [f.log_u]
  have hi : Integrable (fun y => f.z y - f.a * P.U (f.t,y)) f.law :=
    f.integrable_z.sub (f.integrable_U.const_mul _)
  rw [integral_sub hi (integrable_const _),
    integral_sub f.integrable_z (f.integrable_U.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  ring

/-- This comparison is also valid for an initial density which vanishes
off a compact subinterval, including the uniform smoothing of an atom. -/
theorem compare (g : ℝ → ℝ) (hg : Integrable g d.factor) (h0 : 0 ≤ᵐ[d.factor] g)
    (h1 : (∫ y, g y ∂d.factor) = 1)
    (he : Integrable (fun y => g y * log (g y)) d.factor)
    (hU : Integrable (fun y => g y * P.U (f.t,y)) d.factor) :
    (f.entropy + f.a * f.cost) +
        ((∫ y, g y * f.z y ∂d.factor) - ∫ y, f.z y ∂f.law) ≤
      (∫ y, g y * log (g y) ∂d.factor) +
        f.a * ∫ y, g y * P.U (f.t,y) ∂d.factor := by
  obtain ⟨K,hK⟩ := f.bounded
  have hz : Integrable (fun y => g y * f.z y) d.factor := by
    have hi := hg.bdd_mul (c := K) f.mz.aestronglyMeasurable
      (d.ae_factor.mono fun y hy => (Real.norm_eq_abs _).le.trans (hK y hy))
    simpa only [mul_comm] using hi
  have hyp : ∀ᵐ y ∂d.factor, g y - f.u y ≤ g y * log (g y) -
      (g y * f.z y - f.a * (g y * P.U (f.t,y)) - g y * log f.Z) := by
    filter_upwards [h0] with y hy
    have hh := entropy_tangent hy (log (f.u y))
    rw [exp_log (f.u_pos y), f.log_u] at hh
    linarith
  have hdiff : Integrable (fun y => g y * f.z y - f.a * (g y * P.U (f.t,y))) d.factor :=
    hz.sub (hU.const_mul _)
  have hrel : Integrable
      (fun y => g y * f.z y - f.a * (g y * P.U (f.t,y)) - g y * log f.Z) d.factor :=
    hdiff.sub (hg.mul_const _)
  have hi := integral_mono_ae (hg.sub f.integrable_u) (he.sub hrel) hyp
  simp only [Pi.sub_apply] at hi
  rw [integral_sub hg f.integrable_u,
      integral_sub he hrel, integral_sub hdiff (hg.mul_const _),
      integral_sub hz (hU.const_mul _), integral_const_mul, integral_mul_const, h1, f.mass] at hi
  rw [f.dual_identity]
  linarith

/-- Supporting inequality of the log-partition. It is valid without
any linear independence condition on the tests. -/
theorem supporting (g : Fibre P) (ht : f.t = g.t) (ha : f.a = g.a) :
    (∫ y, f.z y ∂g.law) - (∫ y, g.z y ∂g.law) ≤ log f.Z - log g.Z := by
  have hU : Integrable (fun y => g.u y * P.U (f.t,y)) d.factor := by
    rw [ht]
    exact g.integrable_mul g.integrable_U
  have h := f.compare g.u g.integrable_u (ae_of_all _ fun y => (g.u_pos y).le)
    g.mass (g.integrable_mul g.integrable_log) hU
  rw [← g.average, ← g.average, ← g.average,ht,f.dual_identity,ha] at h
  change _ ≤ g.entropy + g.a * g.cost at h
  rw [g.dual_identity] at h
  linarith

/-- No normalized auxiliary Gaussian is needed. The cost of the negative
part is bounded by the mass of one fixed Gaussian on the whole line. -/
theorem entropy_lower {b : ℝ} (hb : 0 < b) :
    1 - (∫ y : ℝ, exp (-(b*P.c) * y^2)) ≤ f.entropy + b * f.cost := by
  let G (y : ℝ) := exp (-(b*P.c) * y^2)
  have hG : Integrable G volume := integrable_exp_neg_mul_sq (mul_pos hb P.c_pos)
  have hGI : Integrable G d.factor := hG.integrableOn
  have hle : (∫ y, G y ∂d.factor) ≤ ∫ y, G y :=
    setIntegral_le_integral hG (ae_of_all _ fun _ => (exp_pos _).le)
  have hpt : ∀ᵐ y ∂d.factor, f.u y - G y ≤
      f.u y * log (f.u y) + b * (f.u y * P.U (f.t,y)) := by
    filter_upwards [d.ae_factor] with y hy
    have h := entropy_tangent (f.u_pos y).le (-(b*P.c) * y^2)
    have hu := mul_le_mul_of_nonneg_left (P.lower _ f.ht _ hy) (mul_pos hb (f.u_pos y)).le
    unfold G
    linarith [mul_pos hb (f.u_pos y)]
  have he := f.integrable_mul f.integrable_log
  have hU := f.integrable_mul f.integrable_U
  have hi := integral_mono_ae (f.integrable_u.sub hGI) (he.add (hU.const_mul b)) hpt
  simp only [Pi.sub_apply,Pi.add_apply] at hi
  rw [integral_sub f.integrable_u hGI, f.mass, integral_add he (hU.const_mul b),
    integral_const_mul] at hi
  rw [entropy, cost, f.average, f.average]
  exact (sub_le_sub_left hle 1).trans hi

theorem cost_nonneg : 0 ≤ f.cost :=
  integral_nonneg_of_ae (f.supported.mono fun _ hy => (P.pos f.ht hy).le)

/-- A finite constant, independent of z, t and the law of the initial price.
In particular there is no assumption of uniform initial entropy. -/
theorem coercive {L : ℝ} (hL : 0 < L) :
    L / 2 * f.cost - d.T^2 * (∫ y : ℝ, exp (-(L / (2*d.T^2)*P.c) * y^2)) ≤
      f.t^2 * f.entropy + L * f.cost := by
  let b := L / (2*d.T^2)
  let Z₀ := ∫ y : ℝ, exp (-(b*P.c) * y^2)
  have ht := d.T_pos
  have hb : 0 < b := by unfold b; positivity
  have hp : 0 ≤ Z₀ := integral_nonneg fun _ => (exp_pos _).le
  have hs : f.t^2 ≤ d.T^2 := pow_le_pow_left₀ f.ht.1 f.ht.2 2
  have hb' : d.T^2 * b = L / 2 := by unfold b; field_simp
  have h1 := mul_le_mul_of_nonneg_left (f.entropy_lower hb) (sq_nonneg f.t)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hb.le) f.cost_nonneg
  rw [hb'] at h2
  change f.t^2 * (1-Z₀) ≤ _ at h1
  change L/2*f.cost - d.T^2*Z₀ ≤ _
  linarith [mul_le_mul_of_nonneg_right hs hp, sq_nonneg f.t]

end Fibre
end
end LSV.Interval
