/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Model
import Foundations.MeasureTheory.WeightedProducts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic test for confinement on an open interval

Only tests that are constant outside a compact set of factor values are
used before passing to the limit. No process or stochastic integral is
required for the estimate against the occupation measure.
-/

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

/-- A translated smooth cutoff. Its transition layer has fixed width. -/
def cutoff (n : ℕ) (s : ℝ) : ℝ := Real.smoothTransition (n + 1 - s)

def primitive (n : ℕ) (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, cutoff n u

theorem cutoff_contDiff (n : ℕ) : ContDiff ℝ 1 (cutoff n) :=
  (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub contDiff_id)

theorem cutoff_antitone (n : ℕ) : Antitone (cutoff n) := by
  intro x y h
  exact Real.smoothTransition.monotone (sub_le_sub_left h _)

theorem primitive_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (primitive n) (cutoff n s) s := by
  have hc := (cutoff_contDiff n).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem primitive_bounds (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ primitive n s ∧ primitive n s ≤ s := by
  refine ⟨intervalIntegral.integral_nonneg hs (fun _ _ => Real.smoothTransition.nonneg _), ?_⟩
  have h := intervalIntegral.integral_mono_on (μ := volume) hs
    ((cutoff_contDiff n).continuous.intervalIntegrable _ _)
    ((continuous_const (y := (1 : ℝ))).intervalIntegrable _ _)
    (fun _ _ => Real.smoothTransition.le_one _)
  simpa [intervalIntegral.integral_const, primitive] using h

theorem primitive_plateau (n : ℕ) {s : ℝ} (hs : (n : ℝ)+1 ≤ s) :
    primitive n s = primitive n (n+1) := by
  have hc := (cutoff_contDiff n).continuous
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0 : ℝ) (n+1)) (hc.intervalIntegrable _ s)]
  have he : EqOn (cutoff n) (fun _ => (0 : ℝ)) (uIcc ((n : ℝ)+1) s) := by
    rw [uIcc_of_le hs]
    exact fun _ hx => Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.1)
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_zero, add_zero]

theorem cutoff_eventually (s : ℝ) :
    ∀ᶠ n : ℕ in atTop, cutoff n s = 1 ∧ deriv (cutoff n) s = 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop s)] with n hn
  have he : cutoff n =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
    filter_upwards [gt_mem_nhds hn] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith)
  exact ⟨he.eq_of_nhds, he.deriv_eq.trans (deriv_const s 1)⟩

namespace Potential
variable {d : Model} (P : Potential d)

def phi (w : ℝ × ℝ) : ℝ := Real.log (P.U w)

def phiY (w : ℝ × ℝ) : ℝ := P.Uy w / P.U w

def phiYY (w : ℝ × ℝ) : ℝ :=
  (P.Uyy w * P.U w - P.Uy w * P.Uy w) / P.U w ^ 2

def ty (z : Point) : ℝ × ℝ := (z.1,z.2.2)

def action (z : Point) : ℝ := P.Ut (ty z) / P.U (ty z) +
  d.b z * P.phiY (ty z) + d.eta z ^ 2 / 2 * P.phiYY (ty z)

def energy (z : Point) : ℝ := (d.eta z * P.phiY (ty z)) ^ 2

def gap (z : Point) : ℝ := P.C - P.action z

def truncatedAction (n : ℕ) (z : Point) : ℝ :=
  cutoff n (P.phi (ty z)) * P.action z +
    deriv (cutoff n) (P.phi (ty z)) * P.energy z / 2

theorem log_derivatives {t y : ℝ} (ht : t ∈ Icc 0 d.T) (hy : y ∈ d.I) :
    HasDerivWithinAt (fun s => P.phi (s,y)) (P.Ut (t,y)/P.U (t,y)) (Icc 0 d.T) t ∧
    HasDerivAt (fun v => P.phi (t,v)) (P.phiY (t,y)) y ∧
    HasDerivAt (fun v => P.phiY (t,v)) (P.phiYY (t,y)) y := by
  have h := (P.pos ht hy).ne'
  exact ⟨(P.dt t ht y hy).log h, (P.dy t ht y hy).log h,
    (P.dyy t ht y hy).div (P.dy t ht y hy) h⟩

theorem truncated_derivatives (n : ℕ) {t y : ℝ} (ht : t ∈ Icc 0 d.T) (hy : y ∈ d.I) :
    HasDerivWithinAt (fun s => primitive n (P.phi (s,y)))
      (cutoff n (P.phi (t,y)) * (P.Ut (t,y)/P.U (t,y))) (Icc 0 d.T) t ∧
    HasDerivAt (fun v => primitive n (P.phi (t,v)))
      (cutoff n (P.phi (t,y)) * P.phiY (t,y)) y ∧
    HasDerivAt (fun v => cutoff n (P.phi (t,v)) * P.phiY (t,v))
      (deriv (cutoff n) (P.phi (t,y)) * P.phiY (t,y) * P.phiY (t,y) +
        cutoff n (P.phi (t,y)) * P.phiYY (t,y)) y := by
  obtain ⟨ht',hy',hyy'⟩ := P.log_derivatives ht hy
  have hc : HasDerivAt (cutoff n) (deriv (cutoff n) (P.phi (t,y))) (P.phi (t,y)) :=
    ((cutoff_contDiff n).differentiable one_ne_zero (P.phi (t,y))).hasDerivAt
  have hchain := (hc.comp y hy').mul hyy'
  exact ⟨(primitive_deriv n _).comp_hasDerivWithinAt t ht',
    (primitive_deriv n _).comp y hy', hchain⟩

theorem truncated_action_eq (n : ℕ) (z : Point) :
    P.truncatedAction n z =
      cutoff n (P.phi (ty z)) * (P.Ut (ty z) / P.U (ty z)) +
      d.b z * (cutoff n (P.phi (ty z)) * P.phiY (ty z)) +
      d.eta z^2 / 2 * (deriv (cutoff n) (P.phi (ty z)) * P.phiY (ty z) *
        P.phiY (ty z) + cutoff n (P.phi (ty z)) * P.phiYY (ty z)) := by
  unfold truncatedAction action energy
  ring

theorem plateau_off_compact (n : ℕ) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ d.I ∧
    ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, y ∉ K →
      primitive n (P.phi (t,y)) = primitive n (n+1) := by
  obtain ⟨K,hK,hI,h⟩ := P.proper (Real.exp (n+1))
  refine ⟨K,hK,hI,fun t ht y hy hnot => primitive_plateau n ?_⟩
  exact (Real.le_log_iff_exp_le (P.pos ht hy)).mpr
    (le_of_not_ge (fun hu => hnot (h t ht y hy hu)))

/-- The factor generator of log U carries the additional negative square. -/
theorem action_identity {z : Point} (hz : z ∈ d.domain) :
    P.action z = (P.Ut (ty z) + d.b z * P.Uy (ty z) +
      d.eta z ^ 2 / 2 * P.Uyy (ty z)) / P.U (ty z) - P.energy z / 2 := by
  have hu : 0 < P.U (ty z) := P.pos hz.1 hz.2
  unfold action energy phiY phiYY
  field_simp
  ring

theorem gap_bound {z : Point} (hz : z ∈ d.domain) :
    P.R (ty z)/P.U (ty z) + P.energy z/2 ≤ P.gap z := by
  have hu : 0 < P.U (ty z) := P.pos hz.1 hz.2
  have h : (P.Ut (ty z) + d.b z * P.Uy (ty z) +
      d.eta z^2 / 2 * P.Uyy (ty z) + P.R (ty z)) / P.U (ty z) ≤ P.C :=
    (div_le_iff₀ hu).mpr (P.drift z.1 hz.1 z.2.1 z.2.2 hz.2)
  rw [add_div] at h
  rw [gap, P.action_identity hz]
  linarith

theorem energy_bound {z : Point} (hz : z ∈ d.domain) :
    P.energy z ≤ 2 * P.gap z := by
  have h : 0 ≤ P.R (ty z)/P.U (ty z) :=
    div_nonneg (P.R_pos hz.1 hz.2).le (P.pos hz.1 hz.2).le
  linarith [P.gap_bound hz]

theorem gap_nonneg {z : Point} (hz : z ∈ d.domain) : 0 ≤ P.gap z := by
  linarith [P.energy_bound hz, show 0 ≤ P.energy z from sq_nonneg _]

theorem truncated_le (n : ℕ) {z : Point} (hz : z ∈ d.domain) :
    P.truncatedAction n z ≤ P.C := by
  have he : 0 ≤ P.energy z := sq_nonneg _
  have hn : deriv (cutoff n) (P.phi (ty z)) ≤ 0 := (cutoff_antitone n).deriv_nonpos
  have hc : cutoff n (P.phi (ty z)) ≤ 1 := Real.smoothTransition.le_one _
  have h0 : 0 ≤ cutoff n (P.phi (ty z)) := Real.smoothTransition.nonneg _
  have hg := P.gap_nonneg hz
  unfold truncatedAction
  unfold gap at hg
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hn he, P.C_pos]

theorem measurable_energy : Measurable P.energy := by
  have m : Measurable ty := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  exact (d.meta'.mul ((P.my.comp m).div (P.mU.comp m))).pow_const 2

theorem measurable_action : Measurable P.action := by
  have m : Measurable ty := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have my := P.my.comp m
  have mu := P.mU.comp m
  exact (((P.mt.comp m).div mu).add (d.mb.mul (my.div mu))).add
    (((d.meta'.pow_const 2).div_const 2).mul
      ((((P.myy.comp m).mul mu).sub (my.mul my)).div (mu.pow_const 2)))

/-- Only the terminal-time weak equation on the specific bounded tests
is needed. No integrability of the untruncated generator is an input. -/
def TruncatedBalance (μ₀ μT : ProbabilityMeasure (ℝ × ℝ)) (m : Measure Point) : Prop :=
  ∀ n : ℕ, Integrable (P.truncatedAction n) m ∧
    (∫ w, primitive n (P.phi (d.T,w.2)) ∂(μT : Measure (ℝ × ℝ))) -
    (∫ w, primitive n (P.phi (0,w.2)) ∂(μ₀ : Measure (ℝ × ℝ))) =
    ∫ z, P.truncatedAction n z ∂m

theorem initial_log {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (h₀ : P.Initial μ₀) :
    Integrable (fun w => P.phi (0,w.2)) (μ₀ : Measure (ℝ × ℝ)) := by
  have ht : (0 : ℝ) ∈ Icc 0 d.T := ⟨le_rfl, d.T_pos.le⟩
  apply h₀.2.2.mono' (P.mU.log.comp (measurable_const.prodMk measurable_snd)).aestronglyMeasurable
  filter_upwards [h₀.1] with w hw
  change ‖Real.log (P.U (0,w.2))‖ ≤ P.U (0,w.2)
  rw [Real.norm_of_nonneg (Real.log_nonneg (P.one_le ht hw))]
  linarith [Real.log_le_sub_one_of_pos (P.pos ht hw)]

theorem initial_primitive_bound (n : ℕ) {μ₀ : ProbabilityMeasure (ℝ × ℝ)}
    (h₀ : P.Initial μ₀) :
    (∫ w, primitive n (P.phi (0,w.2)) ∂(μ₀ : Measure (ℝ × ℝ))) ≤
      ∫ w, P.phi (0,w.2) ∂(μ₀ : Measure (ℝ × ℝ)) := by
  have hi := P.initial_log h₀
  have he : ∀ᵐ w ∂(μ₀ : Measure (ℝ × ℝ)), 0 ≤ primitive n (P.phi (0,w.2)) ∧
      primitive n (P.phi (0,w.2)) ≤ P.phi (0,w.2) := by
    filter_upwards [h₀.1] with w hw
    exact primitive_bounds n (Real.log_nonneg (P.one_le ⟨le_rfl,d.T_pos.le⟩ hw))
  have hc : Continuous (primitive n) := continuous_iff_continuousAt.mpr
    fun s => (primitive_deriv n s).continuousAt
  refine integral_mono_ae (hi.mono' (hc.comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_)
    hi (he.mono fun _ hw => hw.2)
  filter_upwards [he] with w hw
  exact (Real.norm_of_nonneg hw.1).le.trans hw.2

/-- Integrated confinement estimate. The finite occupation measure can
be obtained before superposition. The bound is the initial log moment
plus the time mass times the Lyapunov constant. -/
theorem log_confinement {μ₀ μT : ProbabilityMeasure (ℝ × ℝ)} {m : Measure Point}
    [IsFiniteMeasure m] (h₀ : P.Initial μ₀)
    (hT : ∀ᵐ w ∂(μT : Measure (ℝ × ℝ)), w.2 ∈ d.I)
    (hm : ∀ᵐ z ∂m, z ∈ d.domain) (heq : P.TruncatedBalance μ₀ μT m) :
    Integrable P.action m ∧ Integrable P.energy m ∧
      (∫ z, P.energy z ∂m) ≤ 2 * (m.real univ * P.C +
        ∫ w, P.phi (0,w.2) ∂(μ₀ : Measure (ℝ × ℝ))) := by
  let f := fun (n : ℕ) (z : Point) => P.C - P.truncatedAction n z
  have hi (n : ℕ) : Integrable (f n) m :=
    (integrable_const P.C).sub (heq n).1
  have hnon (n : ℕ) : ∀ᵐ z ∂m, 0 ≤ f n z :=
    hm.mono fun _ hz => sub_nonneg.mpr (P.truncated_le n hz)
  have hbound (n : ℕ) : (∫ z, f n z ∂m) ≤ m.real univ * P.C +
      ∫ w, P.phi (0,w.2) ∂(μ₀ : Measure (ℝ × ℝ)) := by
    have hTn : 0 ≤ ∫ w, primitive n (P.phi (d.T,w.2)) ∂(μT : Measure (ℝ × ℝ)) :=
      integral_nonneg_of_ae (hT.mono fun _ hw =>
        (primitive_bounds n (Real.log_nonneg (P.one_le ⟨d.T_pos.le,le_rfl⟩ hw))).1)
    dsimp only [f]
    rw [integral_sub (integrable_const _) (heq n).1, integral_const, smul_eq_mul, ← (heq n).2]
    linarith [P.initial_primitive_bound n h₀]
  have hlim : ∀ᵐ z ∂m, Tendsto (fun n => f n z) atTop (𝓝 (P.gap z)) := by
    refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [cutoff_eventually (P.phi (ty z))] with n hn
    simp [f, gap, truncatedAction, hn.1, hn.2]
  obtain ⟨hgap,hb⟩ := LSV.nonnegative_fatou_bound f P.gap _ hi
    (measurable_const.sub P.measurable_action).aestronglyMeasurable
    hnon (hm.mono fun _ hz => P.gap_nonneg hz) hbound hlim
  have hea : Integrable P.energy m := by
    apply (hgap.const_mul 2).mono' P.measurable_energy.aestronglyMeasurable
    filter_upwards [hm] with z hz
    rw [Real.norm_of_nonneg (show 0 ≤ P.energy z from sq_nonneg _)]
    exact P.energy_bound hz
  have hac : Integrable P.action m := by
    apply ((integrable_const P.C).sub hgap).congr
    exact ae_of_all _ fun z => by simp [gap]
  refine ⟨hac, hea, ?_⟩
  have h := integral_mono_ae hea (hgap.const_mul 2) (hm.mono fun _ hz => P.energy_bound hz)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hb (by norm_num))

end Potential
end
end LSV.Interval
