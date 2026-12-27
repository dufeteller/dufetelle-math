/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Hypotheses
import LSV.Interval.LogBarrier

/-!
# Logarithmic Lyapunov truncations without a polynomial lower bound
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cutoff primitive cutoff_contDiff cutoff_antitone primitive_plateau
  primitive_deriv primitive_bounds)

namespace Potential
variable (P : Potential d)

theorem positive_U {t y : ℝ} (ht : t ∈ Icc 0 d.T) (hy : y ∈ d.I) : 0 < P.U (t,y) :=
  zero_lt_one.trans_le (P.lower _ ht _ hy)

theorem positive_R {t y : ℝ} (ht : t ∈ Icc 0 d.T) (hy : y ∈ d.I) : 0 < P.R (t,y) :=
  (P.positive_U ht hy).trans_le (P.upper _ ht _ hy)

def phi (w : ℝ × ℝ) : ℝ := Real.log (P.U w)

def phiY (w : ℝ × ℝ) : ℝ := P.Uy w / P.U w

def phiYY (w : ℝ × ℝ) : ℝ :=
  (P.Uyy w * P.U w - P.Uy w * P.Uy w) / P.U w ^ 2

def ty (z : Point) : ℝ × ℝ := (z.1,z.2.2)

def logAction (z : Point) : ℝ := P.Ut (ty z) / P.U (ty z) +
  d.b z * P.phiY (ty z) + d.eta z ^ 2 / 2 * P.phiYY (ty z)

def energy (z : Point) : ℝ := (d.eta z * P.phiY (ty z)) ^ 2

def gap (z : Point) : ℝ := P.C - P.logAction z

def truncatedAction (n : ℕ) (z : Point) : ℝ :=
  cutoff n (P.phi (ty z)) * P.logAction z +
    deriv (cutoff n) (P.phi (ty z)) * P.energy z / 2

theorem log_derivatives {t y : ℝ} (ht : t ∈ Icc 0 d.T) (hy : y ∈ d.I) :
    HasDerivWithinAt (fun s => P.phi (s,y)) (P.Ut (t,y)/P.U (t,y)) (Icc 0 d.T) t ∧
    HasDerivAt (fun v => P.phi (t,v)) (P.phiY (t,y)) y ∧
    HasDerivAt (fun v => P.phiY (t,v)) (P.phiYY (t,y)) y := by
  have h := (P.positive_U ht hy).ne'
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

theorem truncated_logAction_eq (n : ℕ) (z : Point) :
    P.truncatedAction n z =
      cutoff n (P.phi (ty z)) * (P.Ut (ty z) / P.U (ty z)) +
      d.b z * (cutoff n (P.phi (ty z)) * P.phiY (ty z)) +
      d.eta z^2 / 2 * (deriv (cutoff n) (P.phi (ty z)) * P.phiY (ty z) *
        P.phiY (ty z) + cutoff n (P.phi (ty z)) * P.phiYY (ty z)) := by
  unfold truncatedAction logAction energy
  ring

theorem plateau_off_compact (n : ℕ) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ d.I ∧
    ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, y ∉ K →
      primitive n (P.phi (t,y)) = primitive n (n+1) := by
  obtain ⟨K,hK,hI,h⟩ := P.proper (Real.exp (n+1))
  refine ⟨K,hK,hI,fun t ht y hy hnot => primitive_plateau n ?_⟩
  exact (Real.le_log_iff_exp_le (P.positive_U ht hy)).mpr
    (le_of_not_ge (fun hu => hnot (h t ht y hy hu)))

/-- The factor generator of log U carries the additional negative square. -/
theorem logAction_identity {z : Point} (hz : z ∈ d.domain) :
    P.logAction z = (P.Ut (ty z) + d.b z * P.Uy (ty z) +
      d.eta z ^ 2 / 2 * P.Uyy (ty z)) / P.U (ty z) - P.energy z / 2 := by
  have hu : 0 < P.U (ty z) := P.positive_U hz.1 hz.2
  unfold logAction energy phiY phiYY
  field_simp
  ring

theorem gap_bound {z : Point} (hz : z ∈ d.domain) :
    P.R (ty z)/P.U (ty z) + P.energy z/2 ≤ P.gap z := by
  have hu : 0 < P.U (ty z) := P.positive_U hz.1 hz.2
  have h : (P.Ut (ty z) + d.b z * P.Uy (ty z) +
      d.eta z^2 / 2 * P.Uyy (ty z) + P.R (ty z)) / P.U (ty z) ≤ P.C :=
    (div_le_iff₀ hu).mpr (P.drift z.1 hz.1 z.2.1 z.2.2 hz.2)
  rw [add_div] at h
  rw [gap, P.logAction_identity hz]
  linarith

theorem energy_bound {z : Point} (hz : z ∈ d.domain) :
    P.energy z ≤ 2 * P.gap z := by
  have h : 0 ≤ P.R (ty z)/P.U (ty z) :=
    div_nonneg (P.positive_R hz.1 hz.2).le (P.positive_U hz.1 hz.2).le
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

theorem measurable_logAction : Measurable P.logAction := by
  have m : Measurable ty := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have my := P.my.comp m
  have mu := P.mU.comp m
  exact (((P.mt.comp m).div mu).add (d.mb.mul (my.div mu))).add
    (((d.meta'.pow_const 2).div_const 2).mul
      ((((P.myy.comp m).mul mu).sub (my.mul my)).div (mu.pow_const 2)))

/-- Only the terminal-time weak equation on the specific bounded tests
is needed. No integrability of the untruncated generator is an input. -/
theorem initial_log {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (h₀ : P.Initial μ₀) :
    Integrable (fun w => P.phi (0,w.2)) (μ₀ : Measure (ℝ × ℝ)) := by
  have ht : (0 : ℝ) ∈ Icc 0 d.T := ⟨le_rfl, d.T_pos.le⟩
  apply h₀.2.2.mono' (P.mU.log.comp (measurable_const.prodMk measurable_snd)).aestronglyMeasurable
  filter_upwards [h₀.1] with w hw
  change ‖Real.log (P.U (0,w.2))‖ ≤ P.U (0,w.2)
  rw [Real.norm_of_nonneg (Real.log_nonneg (P.lower _ ht _ hw))]
  linarith [Real.log_le_sub_one_of_pos (P.positive_U ht hw)]

theorem initial_primitive_bound (n : ℕ) {μ₀ : ProbabilityMeasure (ℝ × ℝ)}
    (h₀ : P.Initial μ₀) :
    (∫ w, primitive n (P.phi (0,w.2)) ∂(μ₀ : Measure (ℝ × ℝ))) ≤
      ∫ w, P.phi (0,w.2) ∂(μ₀ : Measure (ℝ × ℝ)) := by
  have hi := P.initial_log h₀
  have he : ∀ᵐ w ∂(μ₀ : Measure (ℝ × ℝ)), 0 ≤ primitive n (P.phi (0,w.2)) ∧
      primitive n (P.phi (0,w.2)) ≤ P.phi (0,w.2) := by
    filter_upwards [h₀.1] with w hw
    exact primitive_bounds n (Real.log_nonneg (P.lower _ ⟨le_rfl,d.T_pos.le⟩ _ hw))
  have hc : Continuous (primitive n) := continuous_iff_continuousAt.mpr
    fun s => (primitive_deriv n s).continuousAt
  refine integral_mono_ae (hi.mono' (hc.comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_)
    hi (he.mono fun _ hw => hw.2)
  filter_upwards [he] with w hw
  exact (Real.norm_of_nonneg hw.1).le.trans hw.2
end Potential
end
end LSV.Calibration.V5
