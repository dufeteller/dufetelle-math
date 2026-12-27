/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PrescribedMean
import LSV.Calibration.CIR.CriticalPairing

/-!
# Compensated mass and the critical boundary exponent on an arbitrary calibrated curve

The reference curve carries the physical density and the scalar price law.
No approximation sequence is required.
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR.Reference.Curve
noncomputable section

open LSV.Interval (Cylinder)
open Physical
open Sequence.Limit (step step_pos step_limit step_succ step_le radius radius_pos
  radius_le radius_power radius_succ massConstant half_retained gate gate_bounds
  gate_measurable gate_limit gain gain_nonneg cancel_sum)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {F : Reference D P μ} {L : F.Curve} {S : Strip D}
  {G : Cylinder → ℝ} {C : ℝ} {n : ℕ} {z : ℝ × ℝ}

def massCost (L : F.Curve) (S : Strip D) (r : ℝ) :=
  ∫ z, F.q.q z * L.residual r z^2 ∂S.area

theorem loss_le_mass (L : F.Curve) (S : Strip D) (r : ℝ) :
    (∫ z, L.lossDensity r z ∂S.area) ≤ L.massCost S r := by
  obtain ⟨l,b,_,hb,hq⟩ := F.prices S
  have hf := ae_mono (S.le_base P) L.fibres
  refine integral_mono_ae (L.loss_integrable S r) ?_ (Eventually.mono hf fun _ h =>
    (h.loss_bounds r).2)
  refine (integrable_const (b*(1+bonus P.ν)^2)).mono'
    (F.q.measurable.mul ((L.residual_measurable r).pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [S.ae,hf] with z hz h
  have := h.positive
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul (hq _ hz).2 ?_ (sq_nonneg _) hb.le
  obtain ⟨hl,hu⟩ := (h.retention r).2
  exact sq_le_sq' (by linarith) (by linarith [bonus_pos P.positive])

/-- Condition (C). The sequence can depend on the strip. -/
def MassCompensation (L : F.Curve) (S : Strip D) : Prop :=
  ∃ (C : ℝ) (s : ℕ → ℝ), Tendsto s atTop (𝓝[>] 0) ∧
    ∀ᶠ n in atTop, L.massCost S (s n) ≤ C*(s n)^2

theorem MassCompensation.small_cuts (hc : L.MassCompensation S)
    (hg : L.Energy .price .weighted G) : L.SmallCuts S := by
  obtain ⟨C,s,hs,hc⟩ := hc
  intro B hb ε he
  have ht := ((hg.budget_decay S B).const_mul (3*B*C)).comp hs
  simp only [remainder,mul_zero] at ht
  have ha : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))
  obtain ⟨n,⟨hr,hr'⟩,hn,hp⟩ :=
    ((hs.eventually ha).and (hc.and (ht.eventually (gt_mem_nhds he)))).exists
  have hw := hg.control hr (hg.slope_integrable S hr hr')
  refine ⟨s n,hr,slopeAt P G (s n),hw,?_⟩
  have hh := (L.loss_le_mass S (s n)).trans hn
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 3*B)) (hw.budget_nonneg hb hr)).trans ?_
  refine le_trans (le_of_eq ?_) (le_of_lt hp)
  simp only [Function.comp_apply,speed,slopeAt]
  ring

def smallMass (L : F.Curve) (z : ℝ × ℝ) (s : ℝ) :=
  ∫ y, (Iio s).indicator (fun v => L.conditional (z,v)) y ∂ray

/-- Power control of the conditional probability of (0,s) on one strip. -/
def ConditionalDecay (L : F.Curve) (S : Strip D) : Prop :=
  ∃ (C b : ℝ), 0 ≤ C ∧ 2/3 ≤ b ∧
    ∀ᵐ z ∂S.area, ∀ s ∈ Ioo (0:ℝ) 1, L.smallMass z s ≤ C*s^b

structure Critical (L : F.Curve) (C : ℝ) (z : ℝ × ℝ) : Prop extends L.Fibre z where
  large : 1 ≤ C
  bound : ∀ n : ℕ, L.smallMass z (radius n) ≤ C*step n^2

theorem ConditionalDecay.critical (h : L.ConditionalDecay S) :
    ∃ C ≥ 1, ∀ᵐ z ∂S.area, L.Critical C z := by
  obtain ⟨C,b,hc,hb,hh⟩ := h
  refine ⟨C+1,by linarith,?_⟩
  filter_upwards [hh,ae_mono (S.le_base P) L.fibres] with z hz hf
  refine ⟨hf,by linarith,?_⟩
  rintro (_|n)
  · have hl : L.smallMass z (radius 0) ≤ 1 := by
      refine (integral_mono (hf.density.indicator measurableSet_Iio) hf.density ?_).trans_eq hf.mass
      intro y
      by_cases hy : y ∈ Iio (radius 0)
      · rw [indicator_of_mem hy]
      rw [indicator_of_notMem hy]; exact hf.nonnegative y
    simpa [step] using hl.trans (show 1 ≤ C+1 by linarith)
  have he : radius (n+1) < 1 := by rw [radius_succ]; linarith [radius_le n]
  exact (hz _ ⟨radius_pos _,he⟩).trans
    (mul_le_mul (by linarith) (radius_power _ hb) (by have := radius_pos (n+1); positivity)
      (by linarith))

theorem Critical.residual_bound (h : L.Critical C z) (hn : 0 < n) :
    |L.residual (radius n) z| ≤ massConstant P C * step n^2 := by
  obtain _|n := n
  · omega
  have hb := bonus_pos P.positive
  have he : L.residual (radius (n+1)) z = ∫ y, L.conditional (z,y) -
      chi P.ν (radius (n+1)) y * L.conditional (z,y) ∂ray := by
    rw [integral_sub h.density (h.toFibre.retention _).1,h.mass,residual]
  rw [he]
  refine (abs_integral_le_integral_abs ..).trans ?_
  have hi := (h.density.sub (h.toFibre.retention (radius (n+1))).1).abs
  have hj := (h.density.indicator (measurableSet_Iio (a := radius n))).const_mul (1+bonus P.ν)
  refine (integral_mono hi hj ?_).trans ?_
  · intro y
    simp only [Pi.sub_apply,← one_sub_mul,abs_mul,abs_of_nonneg (h.nonnegative y)]
    by_cases hy : y ∈ Iio (radius n)
    · rw [indicator_of_mem hy]
      refine mul_le_mul_of_nonneg_right ?_ (h.nonnegative y)
      obtain ⟨hl,hu⟩ := chi_bounds P.positive (radius (n+1)) y
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [indicator_of_notMem hy]
    have hh : radius n ≤ y := le_of_not_gt hy
    have := radius_pos n
    simp [chi,radius_succ,not_le.mpr (by linarith : radius n / 8 < y),
      not_le.mpr (by linarith : 2*(radius n/8) < y)]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h.bound n) (by positivity : 0 ≤ 1+bonus P.ν)).trans_eq ?_
  rw [step_succ,massConstant]
  ring

theorem Critical.loss (h : L.Critical C z) (hn : 0 < n) :
    L.lossDensity (radius n) z ≤ F.q.q z * (massConstant P C * step n^2)^2 :=
  (h.toFibre.loss_bounds _).2.trans (mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr ((h.residual_bound hn).trans (le_abs_self _))) h.positive.le)

end
end LSV.Calibration.CIR.Reference.Curve
