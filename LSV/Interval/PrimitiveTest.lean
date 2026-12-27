/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LogProfiles
import LSV.Interval.FactorOnly

/-!
# Testing the interior equation with the truncated logarithm

Subtracting the plateau gives a compactly supported profile. The
subtracted constant cancels because both endpoint laws have mass one.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

def plateauTest (n : ℕ) : UpperCut where
  f s := primitive n s - primitive n (n+1)
  g := cutoff n
  h := deriv (cutoff n)
  df s := (primitive_deriv n s).sub_const _
  dg s := ((cutoff_contDiff n).differentiable one_ne_zero s).hasDerivAt
  cont := (cutoff_contDiff n).continuous_deriv le_rfl
  N := n+1
  zero _ hs := sub_eq_zero.mpr (primitive_plateau n hs.le)

theorem Potential.primitive_profile (P : Potential d) (n : ℕ) :
    ∃ J : FactorTest d,
      (∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, J.u (t,y) =
        primitive n (P.phi (t,y)) - primitive n (n+1)) ∧
      ∀ w ∈ d.domain, J.factorRate w = P.truncatedAction n w := by
  obtain ⟨J,hJ⟩ := (plateauTest n).realization P
  refine ⟨J,fun t ht y hy => (hJ t ht y hy).1,fun w hw => ?_⟩
  obtain ⟨_,ht,hy,he⟩ := hJ w.1 hw.1 w.2.2 hw.2
  rw [P.truncated_action_eq]
  unfold FactorTest.factorRate Potential.ty
  rw [ht,hy,he]
  simp only [plateauTest]
  ring

theorem Model.occupation_past (d : Model) (p : Cylinder → ℝ) :
    (d.occupation p).restrict (Model.past d.T) = d.occupation p := by
  apply Measure.restrict_eq_self_of_ae_mem
  have hm : MeasurableSet (Model.past d.T) := measurable_fst measurableSet_Ioc
  apply (ae_map_iff measurable_point.aemeasurable hm).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  unfold Model.cylinder
  rw [d.base_eq]
  exact Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae d.ae_clock)

private theorem restore_constant (P : Potential d) (n : ℕ) (J : FactorTest d)
    (hJ : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      J.u (t,y) = primitive n (P.phi (t,y)) - primitive n (n+1))
    (ν : ProbabilityMeasure (ℝ × ℝ)) (hν : d.Lives ν) {t : ℝ} (ht : t ∈ Icc 0 d.T)
    (hi : Integrable (fun z => J.u (t,z.2)) (ν : Measure (ℝ × ℝ))) :
    (∫ z, primitive n (P.phi (t,z.2)) ∂(ν : Measure (ℝ × ℝ))) =
      (∫ z, J.u (t,z.2) ∂(ν : Measure (ℝ × ℝ))) + primitive n (n+1) := by
  have he : (fun z : ℝ × ℝ => primitive n (P.phi (t,z.2))) =ᵐ[(ν : Measure (ℝ × ℝ))]
      (fun z => J.u (t,z.2) + primitive n (n+1)) :=
    hν.mono fun z hz => by simp only [hJ t ht _ hz,sub_add_cancel]
  rw [integral_congr_ae he,integral_add hi (integrable_const _),
    integral_const,probReal_univ,one_smul]

theorem InteriorEquation.truncated [IsFiniteMeasure (d.occupation p)]
    (h : InteriorEquation P μ Q p C) :
    P.TruncatedBalance μ (C d.T) (d.occupation p) := by
  intro n
  obtain ⟨J,hv,hr⟩ := P.primitive_profile n
  have hb := J.factor_balance h
  have he : J.factorRate =ᵐ[d.occupation p] P.truncatedAction n :=
    (d.occupation_domain p).mono hr
  have h₀ : (0:ℝ) ∈ Icc 0 d.T := ⟨le_rfl,d.T_pos.le⟩
  have hT : d.T ∈ Icc 0 d.T := ⟨d.T_pos.le,le_rfl⟩
  have hi : d.Lives μ := h.initial ▸ h.lives 0 h₀
  refine ⟨hb.rate.congr he,?_⟩
  rw [restore_constant P n J hv _ (h.lives d.T hT) hT (hb.endpoint _ hT),
    restore_constant P n J hv _ hi h₀ hb.start,add_sub_add_right_eq_sub,
    ← integral_congr_ae he]
  have hh := hb.identity d.T hT
  rw [d.occupation_past] at hh
  exact hh

end
end LSV.Interval
