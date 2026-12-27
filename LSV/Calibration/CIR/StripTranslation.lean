/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WindowBound

/-!
# Quantitative price shift estimate integrated over a strip
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

theorem stripCap_nonneg {τ : ℝ} (hτ : τ ∈ Ioc 0 D.T) : 0 ≤ F.stripCap τ :=
  (integral_nonneg (fun _ => F.energyOn_nonneg 0 _)).trans (F.strip_budget 0 hτ).2

def windowError (τ R c r L d : ℝ) :=
  2*((2*r^F.α*F.stripCap τ + 2/L*F.K*(D.T-τ))/c) +
    4*L/r*(d*(2*R*(D.T-τ)+(F.stripCap τ/c)/(4*F.U.mode.w r)))

theorem strip_translation (q : LSV.Interval.PriceDensity D.T F.Z.Q)
    {τ R c : ℝ} (hτ : τ ∈ Ioc 0 D.T) (hR : 0 < R) (hc : 0 < c)
    (hq : ∀ t ∈ Icc τ D.T, ∀ x ∈ Icc (-(R+1)) (R+1), c ≤ q.q (t,x))
    (n : ℕ) {r L d : ℝ} (hr : 0 < r) (hL : 0 < L) (hd : d ∈ Icc 0 1) :
    IntegrableOn (F.window n R d) (Icc τ D.T) ∧
    (∫ s in Icc τ D.T, F.window n R d s) ≤ F.windowError τ R c r L d := by
  obtain ⟨hi,hb⟩ := F.strip_budget n hτ
  let v := volume.restrict (Icc τ D.T)
  have h₁ := (hi.const_mul (2*r^F.α)).fun_add (integrable_const (2/L*F.K))
  have h₂ := (integrable_const (2*R)).fun_add ((hi.div_const c).div_const (4*F.U.mode.w r))
  have hj := ((h₁.div_const c).const_mul 2).fun_add ((h₂.const_mul d).const_mul (4*L/r))
  let g (s : ℝ) := 2*((2*r^F.α*F.energyOn n s + 2/L*F.K)/c) +
        4*L/r*(d*(2*R+(F.energyOn n s/c)/(4*F.U.mode.w r)))
  have he : ∀ᵐ s ∂v, F.window n R d s ≤ g s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact F.window_bound q n ⟨s,hτ.1.trans_le hs.1,hs.2⟩ hR hc (hq s hs) hr hL hd
  have hk := hj.mono' (F.window_measurable n R d).aestronglyMeasurable
    (he.mono fun s hs => (Real.norm_of_nonneg (F.window_nonneg n R d s)).trans_le hs)
  have hh := integral_mono_ae hk hj he
  rw [integral_add ((h₁.div_const c).const_mul _) ((h₂.const_mul d).const_mul _),
    integral_const_mul,integral_div,integral_add (hi.const_mul _) (integrable_const _),
    integral_const,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add (integrable_const _) ((hi.div_const _).div_const _),
    integral_div,integral_div] at hh
  simp only [integral_const,Measure.real,Measure.restrict_apply_univ,volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hτ.2),smul_eq_mul] at hh
  refine ⟨hk,hh.trans ?_⟩
  unfold windowError
  rw [mul_comm (D.T-τ) (2/L*F.K),mul_comm (D.T-τ) (2*R)]
  have hw := (F.U.mode.bounds hr).1
  have hp := hd.1
  gcongr

theorem price_shift_small {τ R ε : ℝ} (hτ : τ ∈ Ioc 0 D.T) (hR : 0 < R) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[≥] (0:ℝ), ∀ n : ℕ, IntegrableOn (F.window n R d) (Icc τ D.T) ∧
      (∫ s in Icc τ D.T, F.window n R d s) < ε := by
  obtain ⟨q⟩ := LSV.Interval.priceDensity_of_kernel
    ((D.target P).elliptic.kernel D.pos.le) ((D.target P).gaussian F.equation)
  obtain ⟨c,hc,hq⟩ := ((D.target P).scalar_regular F.equation q).strip τ hτ.1 (R+1)
  let f (r : ℝ) := 2*((2*r^F.α*F.stripCap τ+2*r*F.K*(D.T-τ))/c)
  have hc' : Continuous f := by
    have hh := F.positive
    unfold f
    fun_prop (disch := first | positivity | exact Or.inr hh.le)
  have h₀ : f 0 = 0 := by simp [f,Real.zero_rpow F.positive.ne']
  have hf : ∀ᶠ r in 𝓝[>] (0:ℝ), f r < ε :=
    (hc'.continuousWithinAt).eventually (gt_mem_nhds (h₀.trans_lt he))
  obtain ⟨r,hf,hr⟩ := (hf.and self_mem_nhdsWithin).exists
  change 0 < r at hr
  have hh : F.windowError τ R c r r⁻¹ 0 < ε := by
    simpa only [windowError,zero_mul,mul_zero,add_zero,div_inv_eq_mul] using
      (show 2*((2*r^F.α*F.stripCap τ+2*r*F.K*(D.T-τ))/c) < ε from hf)
  have hcont : Continuous (F.windowError τ R c r r⁻¹) := by unfold windowError; fun_prop
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (hcont.continuousAt.eventually (gt_mem_nhds hh))] with d hd hd' hw n
  obtain ⟨hi,hb⟩ := F.strip_translation q hτ hR hc hq n hr (inv_pos.mpr hr)
    (show d ∈ Icc 0 1 from ⟨hd,le_of_lt hd'⟩)
  exact ⟨hi,hb.trans_lt hw⟩

end Sequence
end
end LSV.Calibration.CIR
