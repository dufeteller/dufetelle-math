/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.MomentInverse
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Penalized conditional entropy and the dual problem (Proposition 2)

The background measure may be the scalar marginal times Lebesgue measure
on the factor interval. The potential V below includes its coefficient L.
An admissible competitor may vanish on sets of positive measure.
-/

open MeasureTheory Real LSV.Interval
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- At fixed time, a finite family of tests under the prescribed marginal.
The functions psi are the log partition functions lifted from price space.
Only their integrals against the marginal are needed. -/
structure Problem (Ω ι : Type*) [MeasurableSpace Ω] [Fintype ι] where
  ν : Measure Ω
  τ : ℝ
  positive : 0 < τ
  V : Ω → ℝ
  φ : ι → Ω → ℝ
  psi : (ι → ℝ) → Ω → ℝ
  Z : (ι → ℝ) → ℝ

namespace Problem
variable (F : Problem Ω ι)

def moment (p : Ω → ℝ) (i : ι) := ∫ w, p w * F.φ i w ∂F.ν
def density (θ : ι → ℝ) (w : Ω) :=
  exp (((∑ i, θ i * F.φ i w) - F.V w - F.psi θ w) / F.τ)
def raw (θ : ι → ℝ) := F.moment (F.density θ)

structure Admissible (p : Ω → ℝ) : Prop where
  nonnegative : ∀ᵐ w ∂F.ν, 0 ≤ p w
  integrable : Integrable p F.ν
  mass : (∫ w, p w ∂F.ν) = 1
  entropy : Integrable (fun w => p w * log (p w)) F.ν
  potential : Integrable (fun w => p w * F.V w) F.ν
  tests : ∀ i, Integrable (fun w => p w * F.φ i w) F.ν
  marginal : ∀ θ, Integrable (fun w => p w * F.psi θ w) F.ν ∧
    (∫ w, p w * F.psi θ w ∂F.ν) = F.Z θ

def free (p : Ω → ℝ) :=
  F.τ * (∫ w, p w * log (p w) ∂F.ν) + ∫ w, p w * F.V w ∂F.ν

def primal (ε : ℝ) (m : ι → ℝ) (p : Ω → ℝ) :=
  F.free p + (∑ i, (m i - F.moment p i)^2) / (2*ε)

def dual (ε : ℝ) (m θ : ι → ℝ) :=
  (∑ i, θ i * m i) - F.Z θ - ε/2 * ∑ i, (θ i)^2

/-- Relative entropy written with the zero-mass correction. -/
def remainder (p : Ω → ℝ) (θ : ι → ℝ) (w : Ω) :=
  F.τ * (p w * (log (p w) - log (F.density θ w)) - p w + F.density θ w)

variable {F} {p : Ω → ℝ} {θ : ι → ℝ}

private theorem strict {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    0 < x * (log x - log y) - x + y := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]; simpa
  have he := Real.self_sub_one_lt_mul_log (div_nonneg hx hy.le)
    ((div_eq_one_iff_eq hy.ne').not.mpr hne)
  rw [log_div h.ne' hy.ne'] at he
  have hh := mul_lt_mul_of_pos_left he hy
  rw [mul_sub,mul_div_cancel₀ _ hy.ne',← mul_assoc,mul_div_cancel₀ _ hy.ne'] at hh
  linarith

theorem Admissible.nonneg (hp : F.Admissible p) (θ : ι → ℝ) :
    ∀ᵐ w ∂F.ν, 0 ≤ F.remainder p θ w := by
  filter_upwards [hp.nonnegative] with w hw
  unfold remainder
  apply mul_nonneg F.positive.le
  rcases eq_or_ne (p w) (F.density θ w) with h|h
  · simp [h]
  exact (strict hw (exp_pos _) h).le

theorem Admissible.relative (hp : F.Admissible p) (hq : F.Admissible (F.density θ)) :
    Integrable (F.remainder p θ) F.ν ∧
    (∫ w, F.remainder p θ w ∂F.ν) = F.free p - (∑ i, θ i * F.moment p i) + F.Z θ := by
  let g (i : ι) (w : Ω) := θ i * (p w * F.φ i w)
  have hg (i : ι) : Integrable (g i) F.ν := (hp.tests i).const_mul _
  have hs : Integrable (fun w => ∑ i, g i w) F.ν := integrable_finsetSum _ (fun i _ => hg i)
  have hz := hp.marginal θ
  have hd := hq.integrable.sub hp.integrable
  have he : F.remainder p θ = fun w =>
      F.τ * (p w * log (p w)) + p w * F.V w - (∑ i, g i w) +
        p w * F.psi θ w + F.τ * (F.density θ w - p w) := by
    funext w
    have e : (∑ i, g i w) = p w * ∑ i, θ i * F.φ i w := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by unfold g; ring
    rw [remainder,e,density,log_exp]
    have := F.positive
    field_simp
    ring
  rw [he]
  have hi := (hp.entropy.const_mul F.τ).fun_add hp.potential
  refine ⟨(((hi.sub hs).fun_add hz.1).fun_add (hd.const_mul _)),?_⟩
  erw [integral_add ((hi.sub hs).fun_add hz.1) (hd.const_mul F.τ),
    integral_add (hi.sub hs) hz.1,integral_sub hi hs,
    integral_add (hp.entropy.const_mul _) hp.potential,integral_const_mul,integral_const_mul,
    integral_sub hq.integrable hp.integrable,hq.mass,hp.mass,hz.2,
    integral_finsetSum _ (fun i _ => hg i)]
  simp only [g,integral_const_mul,free,moment,sub_self,mul_zero,add_zero]

/-- Gap identity (G) for all parameters, before any optimization. -/
theorem gap {ε : ℝ} (hε : 0 < ε) (m : ι → ℝ)
    (hp : F.Admissible p) (hq : F.Admissible (F.density θ)) :
    F.primal ε m p - F.dual ε m θ = (∫ w, F.remainder p θ w ∂F.ν) +
      (∑ i, (m i - F.moment p i - ε*θ i)^2)/(2*ε) := by
  have he : (∑ i, (m i - F.moment p i - ε*θ i)^2) =
      (∑ i, (m i - F.moment p i)^2) - 2*ε*((∑ i, θ i*m i) - ∑ i, θ i*F.moment p i) +
        ε^2*(∑ i, (θ i)^2) := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [primal,dual,(hp.relative hq).2,he]
  field_simp
  ring

private theorem tangent (hp : F.Admissible p) (hq : F.Admissible (F.density θ)) :
    0 ≤ F.free p - (∑ i, θ i * F.moment p i) + F.Z θ := by
  rw [← (hp.relative hq).2]
  exact integral_nonneg_of_ae (hp.nonneg θ)

private theorem attained (hq : F.Admissible (F.density θ)) :
    F.free (F.density θ) - (∑ i, θ i * F.raw θ i) + F.Z θ = 0 := by
  rw [raw,← (hq.relative hq).2]
  simp [remainder]

/-- Monotonicity is a consequence of the two entropy comparisons. -/
theorem monotone (h : ∀ a, F.Admissible (F.density a)) : MomentMonotone F.raw := by
  intro a b
  have ha := tangent (h a) (h b)
  have hb := tangent (h b) (h a)
  have hu := attained (h a)
  have hv := attained (h b)
  simp only [raw,sub_mul,mul_sub,Finset.sum_sub_distrib] at hu hv ⊢
  linarith

theorem weak_duality {ε : ℝ} (hε : 0 < ε) (m : ι → ℝ)
    (hp : F.Admissible p) (hq : F.Admissible (F.density θ)) :
    F.dual ε m θ ≤ F.primal ε m p := by
  rw [← sub_nonneg, gap hε m hp hq]
  exact add_nonneg (integral_nonneg_of_ae (hp.nonneg θ)) (by positivity)

/-- The equality case recovers the density even if the competitor vanishes. -/
theorem equality_case {ε : ℝ} (hε : 0 < ε) {m : ι → ℝ}
    (hp : F.Admissible p) (hq : F.Admissible (F.density θ))
    (he : F.primal ε m p = F.dual ε m θ) :
    p =ᵐ[F.ν] F.density θ ∧ ∀ i, m i = F.moment p i + ε * θ i := by
  have hg := gap hε m hp hq
  rw [he,sub_self] at hg
  have hi := integral_nonneg_of_ae (hp.nonneg θ)
  have hn : 0 ≤ (∑ i, (m i - F.moment p i - ε*θ i)^2)/(2*ε) := by positivity
  have hz : (∫ w, F.remainder p θ w ∂F.ν) = 0 := by linarith
  have hv := (integral_eq_zero_iff_of_nonneg_ae (hp.nonneg θ) (hp.relative hq).1).mp hz
  constructor
  · filter_upwards [hp.nonnegative,hv] with w hw hw'
    by_contra hne
    exact (mul_pos F.positive (strict hw (exp_pos _) hne)).ne' hw'
  have he' : (∑ i, (m i - F.moment p i - ε*θ i)^2) = 0 := by
    rw [hz,zero_add] at hg
    exact (div_eq_zero_iff.mp hg.symm).resolve_right (by positivity)
  intro i
  have hi' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he' i
    (Finset.mem_univ _)
  nlinarith only [hi']

/-- Proposition 2 for an admissible exponential family. The hypotheses on raw
moments follow from bounded tests and continuous variation of the family.
The bound and uniqueness do not need linear independence of the tests. -/
theorem optimality (h : ∀ a, F.Admissible (F.density a))
    (hc : Continuous F.raw) (b : ι → ℝ) (hb : ∀ a i, ‖F.raw a i‖ ≤ ‖b i‖)
    {ε : ℝ} (hε : 0 < ε) (m : ι → ℝ) :
    ∃ a : ι → ℝ, corrected F.raw ε a = m ∧ ε * ‖a‖ ≤ ‖m‖ + ‖b‖ ∧
      F.primal ε m (F.density a) = F.dual ε m a ∧
      F.dual ε m a = F.free (F.density a) + ε/2 * ∑ i, (a i)^2 ∧
      (∀ u, F.dual ε m u ≤ F.dual ε m a ∧ (F.dual ε m u = F.dual ε m a → u = a)) ∧
      (∀ p, F.Admissible p → F.dual ε m a ≤ F.primal ε m p ∧
        (F.primal ε m p = F.dual ε m a → p =ᵐ[F.ν] F.density a)) := by
  obtain ⟨a,ha⟩ := corrected_surjective hc b hb hε m
  have e (i : ι) : m i = F.moment (F.density a) i + ε * a i := (congrFun ha i).symm
  have hval : F.primal ε m (F.density a) = F.dual ε m a := by
    rw [← sub_eq_zero, gap hε m (h a) (h a)]
    simp [remainder,e]
  refine ⟨a,ha,?_,hval,?_,?_,fun p hp =>
    ⟨weak_duality hε m hp (h a),fun he => (equality_case hε hp (h a) he).1⟩⟩
  · have eq : ε • a = m - F.raw a := by
      funext i
      simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,e,raw]
      ring
    have hu := norm_sub_le m (F.raw a)
    rw [← eq, norm_smul,Real.norm_eq_abs,abs_of_pos hε] at hu
    exact hu.trans (add_le_add_right ((pi_norm_le_iff_of_nonneg (norm_nonneg b)).mpr
      fun i => (hb a i).trans (norm_le_pi_norm b i)) _)
  · rw [← hval,primal]
    simp only [e,add_sub_cancel_left,mul_pow,← Finset.mul_sum]
    field_simp
  intro u
  refine ⟨(weak_duality hε m (h a) (h u)).trans_eq hval, fun he => ?_⟩
  have hu := (equality_case hε (h a) (h u) (hval.trans he.symm)).2
  funext i
  exact mul_left_cancel₀ hε.ne' (add_left_cancel ((hu i).symm.trans (e i)))

/-- Joint parameter dependence, including the prescribed vector m. Only
continuity at fixed dual vector is needed for the moving raw moments. -/
theorem continuous_optimizer {X : Type*} [TopologicalSpace X]
    (G : X → Problem Ω ι) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t a, (G t).Admissible ((G t).density a))
    (hc : ∀ a, Continuous (fun t => (G t).raw a))
    {m a : X → ι → ℝ} (hm : Continuous m)
    (ha : ∀ t, corrected (G t).raw ε (a t) = m t) : Continuous a := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let r (t : X) := corrected (G t).raw ε (a u)
  let C := Real.sqrt (Fintype.card ι : ℝ) / ε
  have hr : Continuous r := (hc (a u)).add (continuous_const (y := ε • a u))
  have he : r u = m u := ha u
  have ht : Filter.Tendsto (fun t => C * ‖m t - r t‖) (𝓝 u) (𝓝 0) := by
    have hh := (((hm.sub hr).norm).tendsto u).const_mul C
    simpa only [Pi.sub_apply,he,sub_self,norm_zero,mul_zero] using hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) ht
  have hb := ((G t).monotone (h t)).inverse_bound hε (a t) (a u)
  rwa [ha] at hb

end Problem

end
end LSV.Calibration.V5
