/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Frozen
import LSV.Calibration.V5.Envelope

/-!
# Absolute continuity of the optimal dual value on every positive strip
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ)

variable (τ : J.D.Time)

def optimizer (m : ℝ → ι → ℝ) (s : ℝ) := J.θ (J.date τ s,m s)
def value (m : ℝ → ι → ℝ) (s : ℝ) :=
  (∑ i, J.optimizer τ m s i * m s i) - J.frozen τ J.Z.Q s (J.optimizer τ m s) -
    J.ε/2 * ∑ i, (J.optimizer τ m s i)^2

def envelopeRate (m : ℝ → ι → ℝ) (s : ℝ) :=
  (∑ i, J.optimizer τ m s i * J.rate s (m s) i) -
    J.frozenRate τ J.Z.Q s (J.optimizer τ m s)

theorem value_eq (m : ℝ → ι → ℝ) {s : ℝ} (hs : s ∈ Icc τ.val J.D.T) :
    J.value τ m s = J.energy m (J.date τ s) := by
  unfold value optimizer frozen energy Stage.dual Stage.Z temp
  simp only [show (J.date τ s).val = s from J.time_eq τ hs]

theorem maximum (m : ℝ → ι → ℝ) {s : ℝ} (hs : s ∈ Icc τ.val J.D.T) (v : ι → ℝ) :
    (∑ i, v i * m s i) - J.frozen τ J.Z.Q s v - J.ε/2 * ∑ i, (v i)^2 ≤ J.value τ m s := by
  have he := (J.A.maximum (J.Z.Q ↑(J.date τ s)) (J.temp τ s) (m s) J.penalty v).1
  unfold value optimizer θ frozen
  unfold Stage.dual Stage.Z at he
  simp only [show (J.date τ s).val = s from J.time_eq τ hs] at he ⊢
  exact he

theorem evolution (eq : V5.PriceEquation J.D.a J.D.T J.Z.Q)
    {m : ℝ → ι → ℝ} (hm : Continuous m) {b : ℝ} (hb : b ∈ Icc τ.val J.D.T)
    (hs : J.Solves m b) :
    IntegrableOn (J.envelopeRate τ m) (Icc τ.val b) ∧
    J.energy m (J.date τ b) - J.energy m τ =
      ∫ s in Ioc τ.val b, J.envelopeRate τ m s := by
  have ht := τ.2.1
  have sub : Icc τ.val b ⊆ Icc τ.val J.D.T := Icc_subset_Icc_right hb.2
  have sub' : Icc τ.val b ⊆ Icc 0 b := Icc_subset_Icc_left ht.le
  let g (s : ℝ) := J.rate s (m s)
  let θ := J.optimizer τ m
  have hc := J.continuous.comp ((J.date_continuous τ).prodMk hm)
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hm.continuousOn (s := Icc 0 b))
  have hg : ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc τ.val b, ‖g s‖ ≤ K := by
    obtain ⟨K,hK,k⟩ := J.bounded R
    refine ⟨K,hK,fun s h => ?_⟩
    have hu : s ∈ Ioc 0 J.D.T := ⟨ht.trans_le h.1,(sub h).2⟩
    simp only [g,rate,hu,dite_true]
    exact k _ (hR _ (sub' h))
  have hinc (s : ℝ) (h : s ∈ Icc τ.val b) : m s = m τ.val + ∫ r in Ioc τ.val s, g r := by
    have ha : τ.val ∈ Icc 0 b := ⟨ht.le,hb.1⟩
    rw [hs.2 _ (sub' h),hs.2 _ ha,← Interval.primitive_increment hs.1 ha (sub' h) h.1]
    abel
  obtain ⟨h₁,h₂⟩ := J.control τ
  have hd := J.frozenRate_diagonal τ h₁ h₂ hc
  have hmod : Interval.NearDiagonal (fun s u => J.frozenRate τ J.Z.Q s (θ u)) τ.val b := by
    intro η hη
    obtain ⟨δ,hδ,h⟩ := hd η hη
    exact ⟨δ,hδ,fun s hs u hu => h _ (sub hs) _ (sub hu)⟩
  have hfix (v : ι → ℝ) : IntegrableOn (fun s => J.frozenRate τ J.Z.Q s v) (Icc τ.val b) ∧
      ∀ s ∈ Icc τ.val b, J.frozen τ J.Z.Q s v - J.frozen τ J.Z.Q τ.val v =
        ∫ r in Ioc τ.val s, J.frozenRate τ J.Z.Q r v :=
    ⟨(J.frozenRate_integrable τ eq h₁ h₂ (v := fun _ => v) continuous_const).mono_set sub,
      fun s h => J.frozen_increment τ eq v s (sub h)⟩
  obtain ⟨hi,he⟩ := V5.envelope_along_moments (ε := J.ε) hb.1 (J.frozen τ J.Z.Q) (J.frozenRate τ J.Z.Q)
    θ m g hc (hs.1.mono_set sub') hg hinc (fun s h => J.maximum τ m (sub h)) hfix
    ((J.frozenRate_integrable τ eq h₁ h₂ hc).mono_set sub) hmod
  have ht₀ := J.value_eq τ m (left_mem_Icc.mpr τ.2.2)
  rw [show J.date τ τ.val = τ from Subtype.ext (J.time_eq τ (left_mem_Icc.mpr τ.2.2))] at ht₀
  rw [← J.value_eq τ m hb,← ht₀]
  exact ⟨hi,he⟩

end Scheme

end
end LSV.Calibration.CIR
