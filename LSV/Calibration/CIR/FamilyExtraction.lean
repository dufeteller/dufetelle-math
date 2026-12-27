/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyModulus
import LSV.CompactAsymptoticTestModulus

/-!
# Simultaneous extraction of regularized laws at all dates
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}

namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}

open Sequence.Limit.WeakSolution (secondBudget)
variable (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))


open V5.Tests (value)
theorem time_control (f : smoothCompactTests) (n : ℕ) {s t : ℝ}
    (hs : s ∈ Icc 0 D.T) (ht : t ∈ Icc 0 D.T) :
    |value f (F.ν n t)-value f (F.ν n s)| ≤ |Stage.envelope P D f| * dist t s := by
  have he : Stage.envelope P (D.withTarget (F.target n)) f = Stage.envelope P D f := by
    simp only [Stage.envelope,Market.withTarget,(F.same n).2.1]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)
  rw [← he,← Real.dist_eq]
  rcases le_total s t with h|h
  · rw [Real.dist_eq t s,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (F.U n).h.observable_bound (F.U n).core f hs.1 h ht.2
  rw [dist_comm,dist_comm t s,Real.dist_eq s t,abs_of_nonneg (sub_nonneg.mpr h)]
  exact (F.U n).h.observable_bound (F.U n).core f ht.1 h hs.2

structure Narrow where
  σ : ℕ → ℕ
  strict : StrictMono σ
  law : ℝ → ProbabilityMeasure (ℝ × ℝ)
  continuous : Continuous law
  start : law 0 = μ
  lives : ∀ t, ∀ᵐ z ∂(law t : Measure (ℝ × ℝ)), 0 ≤ z.2
  narrow : ∀ t ∈ Icc 0 D.T, Tendsto (fun n => F.ν (σ n) t) atTop (𝓝 (law t))

include hi in
theorem extract : Nonempty F.Narrow := by
  let : MetricSpace (ProbabilityMeasure (ℝ × ℝ)) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨K,hK,hh,hl⟩ := F.compact_laws hi
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν : ℕ → Icc (0:ℝ) D.T → K := fun n t => ⟨F.ν n t,hh n t t.property⟩
  obtain ⟨φ,hφ⟩ := V5.Tests.exists_core
  let G (u : K) (i : ℕ) := value (φ i) u.val
  have hc : Continuous G :=
    continuous_pi fun i => (V5.Tests.continuous_value (φ i)).comp continuous_subtype_val
  have hg : Function.Injective G := fun _ _ h => Subtype.ext (hφ.separates (congrFun h))
  obtain ⟨u,σ,hσ,hu⟩ := asymptotic_arzela_ascoli ν
    (compact_asymptotic_modulus_of_separating_tests G hc hg ν fun i =>
      ⟨_,abs_nonneg (Stage.envelope P D (φ i)),0,fun n _ t s =>
        F.time_control (φ i) n s.property t.property⟩)
  let v (t : ℝ) := (u (scalarTimeClamp D.T D.pos.le t)).val
  have he (t : ℝ) (ht : t ∈ Icc 0 D.T) : v t = (u ⟨t,ht⟩).val := by
    have hh : scalarTimeClamp D.T D.pos.le t = (⟨t,ht⟩ : Icc (0:ℝ) D.T) :=
      Subtype.ext (scalarTimeClamp_value _ _ _ ht)
    unfold v
    rw [hh]
  have hv (t : ℝ) (ht : t ∈ Icc 0 D.T) :
      Tendsto (fun n => F.ν (σ n) t) atTop (𝓝 (v t)) := by
    rw [he t ht]
    exact continuous_subtype_val.continuousAt.tendsto.comp (hu.tendsto_at ⟨t,ht⟩)
  refine ⟨σ,hσ,v,?_,?_,fun t => hl _ (u _).property,hv⟩
  · exact continuous_subtype_val.comp (u.continuous.comp (scalarTimeClamp D.T D.pos.le).continuous)
  have h₀ := hv 0 ⟨le_rfl,D.pos.le⟩
  simp only [F.joint_start] at h₀
  exact tendsto_nhds_unique h₀ tendsto_const_nhds

end Family

end Regularization

end
end LSV.Calibration.CIR
