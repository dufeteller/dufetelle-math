/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.BandRate

/-!
# Integral energy identity (43) along the actual optimized moments

There is no differentiability hypothesis on the maximizing parameters.
-/

open MeasureTheory Set Real Filter
open scoped Topology
open LSV.Interval (Parameter)
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {ε : ℝ}

namespace Band
variable (W : Band P ι) (J : Stage.Projection W.A Z ε) (φ : ι → smoothCompactTests)
  (hφ : W.A.test = fun i => boundedTest (φ i))
  (B : Bounds P D) (H : Target d)

def value (m : ℝ → ι → ℝ) (s : ℝ) :=
  (∑ i, W.optimizer J m s i * m s i) - W.frozen Z.Q s (W.optimizer J m s) -
    ε/2 * ∑ i, (W.optimizer J m s i)^2

theorem value_eq (m : ℝ → ι → ℝ) {s : ℝ} (hs : s ∈ Icc W.τ d.T) :
    W.value J m s = J.energy m (W.date s) := by
  unfold value optimizer frozen family Stage.Projection.energy Problem.dual Stage.system
  simp only [Stage.problem,W.date_eq hs]

theorem maximum (m : ℝ → ι → ℝ) {s : ℝ} (hs : s ∈ Icc W.τ d.T) (v : ι → ℝ) :
    (∑ i, v i * m s i) - W.frozen Z.Q s v - ε/2 * ∑ i, (v i)^2 ≤ W.value J m s := by
  have he := J.maximum (W.date s,m s) v
  unfold value optimizer frozen family
  simp only [Stage.system,Problem.dual,Stage.problem,W.date_eq hs] at he ⊢
  exact he

include hφ B H in
theorem evolution (hε : 0 < ε) (eq : PriceEquation d.a d.T Z.Q)
    {m : ℝ → ι → ℝ} (hm : Continuous m) {b : ℝ} (hb : b ∈ Icc W.τ d.T)
    (hs : J.Solves φ m b) :
    IntegrableOn (W.power J φ m) (Icc W.τ b) ∧
    J.energy m (W.date b) - J.energy m (W.date W.τ) =
      ∫ s in Ioc W.τ b, W.power J φ m s := by
  have ht := W.hτ.1
  have sub : Icc W.τ b ⊆ Icc W.τ d.T := Icc_subset_Icc_right hb.2
  have sub' : Icc W.τ b ⊆ Icc 0 b := Icc_subset_Icc_left ht.le
  let g (s : ℝ) := J.rate φ s (m s)
  let θ := W.optimizer J m
  have hc := W.optimizer_continuous J hm
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hm.continuousOn (s := Icc 0 b))
  have hg : ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc W.τ b, ‖g s‖ ≤ K := by
    obtain ⟨K,hK,k⟩ := J.bounded W.large hε φ B H R
    refine ⟨K,hK,fun s h => ?_⟩
    have hu : s ∈ Ioc 0 d.T := ⟨ht.trans_le h.1,(sub h).2⟩
    simp only [g,Stage.Projection.rate,hu,dite_true]
    exact k _ (hR _ (sub' h))
  have hinc (s : ℝ) (h : s ∈ Icc W.τ b) : m s = m W.τ + ∫ r in Ioc W.τ s, g r := by
    have ha : W.τ ∈ Icc 0 b := ⟨ht.le,hb.1⟩
    rw [hs.2 _ (sub' h),hs.2 _ ha,← Interval.primitive_increment hs.1 ha (sub' h) h.1]
    abel
  obtain ⟨h₁,h₂⟩ := W.control φ hφ
  have hd := W.frozenRate_diagonal Z H h₁ h₂ hc
  have hmod : Interval.NearDiagonal (fun s u => W.frozenRate Z.Q s (θ u)) W.τ b := by
    intro η hη
    obtain ⟨δ,hδ,h⟩ := hd η hη
    exact ⟨δ,hδ,fun s hs u hu => h _ (sub hs) _ (sub hu)⟩
  have hfix (v : ι → ℝ) : IntegrableOn (fun s => W.frozenRate Z.Q s v) (Icc W.τ b) ∧
      ∀ s ∈ Icc W.τ b, W.frozen Z.Q s v - W.frozen Z.Q W.τ v =
        ∫ r in Ioc W.τ s, W.frozenRate Z.Q r v :=
    ⟨(W.frozenRate_integrable Z H eq h₁ h₂ (v := fun _ => v) continuous_const).mono_set sub,
      fun s h => W.frozen_increment Z H eq φ hφ v s (sub h)⟩
  obtain ⟨hi,he⟩ := envelope_along_moments (ε := ε) hb.1 (W.frozen Z.Q) (W.frozenRate Z.Q)
    θ m g hc (hs.1.mono_set sub') hg hinc (fun s h => W.maximum J m (sub h)) hfix
    ((W.frozenRate_integrable Z H eq h₁ h₂ hc).mono_set sub) hmod
  have hpower : EqOn (W.power J φ m) (fun s => (∑ i, θ s i * g s i) -
      W.frozenRate Z.Q s (θ s)) (Icc W.τ b) := fun _ h => W.power_eq J φ hφ B H m (sub h)
  refine ⟨hi.congr_fun hpower.symm measurableSet_Icc,?_⟩
  rw [← W.value_eq J m hb,← W.value_eq J m (left_mem_Icc.mpr W.hτ.2),
    setIntegral_congr_fun measurableSet_Ioc (hpower.mono Ioc_subset_Icc_self)]
  exact he

end Band
end
end LSV.Calibration.V5
