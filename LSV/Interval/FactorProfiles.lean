/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ProductAction
import LSV.Interval.KernelTransfer

/-!
# Compactly supported time-dependent factor profiles

Only the value and the three derivatives used in the generator are
required. In particular no derivative mixing time and space is needed.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

open FactorKernel

structure Profile (d : Model) (K : Set ℝ) (u : ℝ × ℝ → ℝ) : Prop where
  measurable : Measurable u
  continuous : ContinuousOn u (Icc 0 d.T ×ˢ (univ : Set ℝ))
  outside : ∀ t ∈ Icc 0 d.T, ∀ y ∉ K, u (t,y) = 0

structure FactorTest (d : Model) where
  K : Set ℝ
  compact : IsCompact K
  inside : K ⊆ d.I
  u : ℝ × ℝ → ℝ
  ut : ℝ × ℝ → ℝ
  uy : ℝ × ℝ → ℝ
  uyy : ℝ × ℝ → ℝ
  value : Profile d K u
  time : Profile d K ut
  first : Profile d K uy
  second : Profile d K uyy
  dt : ∀ t ∈ Icc 0 d.T, ∀ y, HasDerivWithinAt (fun s => u (s,y)) (ut (t,y)) (Icc 0 d.T) t
  dy : ∀ t ∈ Icc 0 d.T, ∀ y, HasDerivAt (fun z => u (t,z)) (uy (t,y)) y
  dyy : ∀ t ∈ Icc 0 d.T, ∀ y, HasDerivAt (fun z => uy (t,z)) (uyy (t,y)) y

def convolved (b : Bump) (u : ℝ × ℝ → ℝ) (w : Point) :=
  average b (fun a => u (w.1,a)) w.2.2

namespace Profile
variable {K : Set ℝ} {u : ℝ × ℝ → ℝ} {t : ℝ} (h : Profile d K u)

include h

theorem space (ht : t ∈ Icc 0 d.T) : Continuous (fun a => u (t,a)) := by
  apply continuousOn_univ.mp
  exact h.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨ht,mem_univ _⟩)

theorem times (a : ℝ) : ContinuousOn (fun s => u (s,a)) (Icc 0 d.T) :=
  h.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hs => ⟨hs,mem_univ _⟩)

theorem support (hk : IsCompact K) (ht : t ∈ Icc 0 d.T) :
    HasCompactSupport (fun a => u (t,a)) :=
  HasCompactSupport.of_support_subset_isCompact hk fun a ha =>
    by_contra fun hn => ha (h.outside _ ht a hn)

theorem bound (hk : IsCompact K) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ t ∈ Icc 0 d.T, ∀ a, ‖u (t,a)‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn
    (h.continuous.mono (fun _ hw => ⟨hw.1,mem_univ _⟩))
  refine ⟨max M 0,le_max_right _ _,fun t ht a => ?_⟩
  by_cases ha : a ∈ K
  · exact (hM (t,a) ⟨ht,ha⟩).trans (le_max_left _ _)
  rw [h.outside t ht a ha,norm_zero]
  exact le_max_right _ _

theorem averaged (b : Bump) {w : Point} (ht : w.1 ∈ Icc 0 d.T) :
    (∫ a in K, u (w.1,a) * kernel b (w.2.2-a)) = convolved b u w :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => by
    rw [h.outside _ ht a ha,zero_mul]

theorem approximation (hk : IsCompact K) {B : ℕ → Bump}
    (hb : Tendsto (fun n => (B n).rOut) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : Point, w.1 ∈ Icc 0 d.T →
      (∀ n, ‖convolved (B n) u w‖ ≤ M) ∧
      Tendsto (fun n => convolved (B n) u w) atTop (𝓝 (u (Potential.ty w))) := by
  obtain ⟨M,hM,hu⟩ := h.bound hk
  exact ⟨M,hM,fun w ht => ⟨fun n => estimate _ _ _ _ (fun a _ => hu _ ht a),
    convergence hb (h.space ht) (h.support hk ht) w.2.2⟩⟩

end Profile
end
end LSV.Interval
