/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.TransitionExpectation
import Foundations.MeasureTheory.SignedHistory
import Foundations.MeasureTheory.SignedKernelTest
import Foundations.MeasureTheory.L2TransitionPath
import Foundations.Analysis.AnalyticMarkedPropagation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! Chronological signed propagation and bounded Borel observation products. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
  {μ : Measure E} {Q : ι → Measure E} {P : Measure (ι → E)}
  {F : ι → ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {K : ι → ι → Kernel E E}

open DufetelleMath.Analysis

variable [IsProbabilityMeasure P] {a : ι}

theorem RepresentsSignedHistory.propagate
    (hk : IsL2KernelFlow Q F K) (ha : ∀ t, a ≤ t)
    (hl : HasTransitionLaw (fun t => K a t ∘ₘ Q a) K P) (hac : ∀ t, Q t ≪ μ)
    (hi : ∀ t, ∀ v : Lp ℝ 2 μ, Integrable (fun z => v z) (Q t))
    (hp : ∀ s t, s ≤ t → ∀ v : Lp ℝ 2 μ, (∀ᵐ z ∂μ, 0 ≤ v z) → ∀ᵐ z ∂μ, 0 ≤ F s t v z)
    {s t : ι} (hst : s ≤ t) {W : (ι → E) → ℝ} {v : Lp ℝ 2 μ}
    (hw : IsBoundedHistory s W) (h : RepresentsSignedHistory P Q s W v) :
    RepresentsSignedHistory P Q t W (F s t v) := by
  intro f hf B hb
  have hm := hk.markov s t
  let k := fun z => ∫ y, f y ∂K s t z
  have hkm : Measurable k := hf.stronglyMeasurable.integral_kernel.measurable
  have hkb (z : E) : ‖k z‖ ≤ B := by
    simpa [k] using norm_integral_le_of_norm_le_const (μ := K s t z) (ae_of_all _ hb)
  refine Eq.trans ?_ ((h k hkm B hkb).trans (hk.integral_signed hac hi hp hst v f hf hb).symm)
  obtain ⟨I,g,M,hI,hg,hM,he⟩ := hw
  simp_rw [he]
  exact hl.history_integral (hk.consistent ha) hk.diagonal hst I hI g hg hM f hf hb

variable {D : Type*}

local notation "H" => (Lp ℝ 2 μ)
local notation "Op" => (H →L[ℝ] H)

/-- The pivot obtained by propagation followed by multiplication at each date
represents the entire signed observation history. Repeated dates are allowed. -/
theorem IsL2KernelFlow.marked_history
    (hk : IsL2KernelFlow Q F K) (ha : ∀ t, a ≤ t)
    (hl : HasTransitionLaw (fun t => K a t ∘ₘ Q a) K P) (hac : ∀ t, Q t ≪ μ)
    (hi : ∀ t, ∀ v : H, Integrable (fun z => v z) (Q t))
    (hp : ∀ s t, s ≤ t → ∀ v : H, (∀ᵐ z ∂μ, 0 ≤ v z) → ∀ᵐ z ∂μ, 0 ≤ F s t v z)
    (e : H) (he : ∀ᵐ z ∂μ, e z = 1) (y : D)
    {n : ℕ} (d : Fin (n+1) → ι) (hd : Monotone d) (hd₀ : d 0 = a)
    (Z : Fin n → D → Op) (M : Fin n → Op)
    (hZ : ∀ i, Z i y = F (d i.castSucc) (d i.succ))
    (m : Fin n → E → ℝ) (hm : ∀ i, Measurable (m i))
    {N : Fin n → ℝ} (hb : ∀ i z, ‖m i z‖ ≤ N i)
    (hM : ∀ i, ∀ v : H, ∀ᵐ z ∂μ, M i v z = m i z * v z) :
    let W := fun ω : ι → E => ∏ i : Fin n, m i (ω (d i.succ))
    let steps := List.ofFn fun i => (Z i,M i)
    IsBoundedHistory (d (Fin.last n)) W ∧
      RepresentsSignedHistory P Q (d (Fin.last n)) W (markedLinearPropagation steps y e) := by
  induction n with
  | zero =>
    have h₀ : P.map (fun ω => ω a) = Q a := by
      rw [hl.marginal,hk.diagonal,Measure.id_comp]
    simp only [Fin.last_zero,hd₀,Finset.univ_eq_empty,Finset.prod_empty,List.ofFn_zero,
      markedLinearPropagation,List.foldl_nil]
    exact ⟨isBoundedHistory_one a,representsSignedHistory_one h₀ (hac a) he⟩
  | succ n ih =>
    let d' : Fin (n+1) → ι := fun i => d i.castSucc
    have hd' : Monotone d' := hd.comp (fun i j hij => Fin.castSucc_le_castSucc_iff.mpr hij)
    have hprev := ih d' hd' hd₀ (fun i => Z i.castSucc) (fun i => M i.castSucc)
      (fun i => hZ i.castSucc) (fun i => m i.castSucc) (fun i => hm i.castSucc)
      (N := fun i => N i.castSucc) (fun i => hb i.castSucc) (fun i => hM i.castSucc)
    have hst : d' (Fin.last n) ≤ d (Fin.last (n+1)) := hd (Fin.le_last _)
    have hprop := hprev.2.propagate hk ha hl hac hi hp hst hprev.1
    have hp' := hprop.mark (hac _) (hm (Fin.last n)) (hb (Fin.last n))
      (hM (Fin.last n) _)
    have hf' := hprev.1.mark hst (hm (Fin.last n)) (hb (Fin.last n))
    dsimp only
    simp only [Fin.prod_univ_castSucc (n := n),List.ofFn_succ' (n := n),markedLinearPropagation,
      List.concat_eq_append,List.foldl_concat,hZ (Fin.last n)]
    exact ⟨hf',hp'⟩

end DufetelleMath.MeasureTheory
