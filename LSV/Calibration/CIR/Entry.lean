/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Trial

/-!
# The initial energy estimate of (4.6) for arbitrary dual sequences
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
def Potential.Initial (U : Potential) (μ : ProbabilityMeasure (ℝ × ℝ)) : Prop :=
  (∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2) ∧
    Integrable (fun w => U.U w.2) (μ : Measure (ℝ × ℝ))

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (μ : ProbabilityMeasure (ℝ × ℝ))
  {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  (w : Ω → ℝ × ℝ) (hw : Measurable w)
  (hw₀ : ν.map w = (μ : Measure (ℝ × ℝ)))

include hw hw₀ in
theorem trial_integral (ε : ℝ) (t : Ioi (0:ℝ)) (v : ι → ℝ) (Q : ProbabilityMeasure ℝ)
    (X : Ω → ℝ) (hX : Measurable X) (hQ : ν.map X = (Q : Measure ℝ)) :
    let H := fun ω => A.trial ε t v (w ω) (X ω)
    Integrable H ν ∧ (∫ ω, H ω ∂ν) = A.dual Q t ε (A.initial μ) v := by
  intro H
  have hi (i : ι) : Integrable (fun ω => v i * A.values (w ω) i) ν := by
    apply Integrable.const_mul
    apply Integrable.of_bound ((boundedTest (A.test i)).continuous.measurable.comp hw).aestronglyMeasurable
      (A.B i)
    exact ae_of_all _ fun ω => (boundedTest (A.test i)).norm_coe_le_norm _
  have hsum : Integrable (fun ω => ∑ i, v i * A.values (w ω) i) ν :=
    integrable_finsetSum _ fun i _ => hi i
  have hp : Integrable (fun x => (A.slice (t,v,x)).psi) (ν.map X) := by
    rw [hQ]
    exact A.psi_integrable Q t v
  have hpsi : Integrable (fun ω => (A.slice (t,v,X ω)).psi) ν :=
    (integrable_map_measure hp.aestronglyMeasurable hX.aemeasurable).mp hp
  let c := ε / 2 * ∑ i, (v i)^2
  have hleft : Integrable (fun ω => (∑ i, v i * A.values (w ω) i) - c) ν :=
    hsum.sub (integrable_const _)
  have he : (∫ ω, ∑ i, v i * A.values (w ω) i ∂ν) = ∑ i, v i * A.initial μ i := by
    rw [integral_finsetSum _ fun i _ => hi i]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,initial, ← hw₀]
    exact congrArg (v i * ·) (integral_map hw.aemeasurable
      (boundedTest (A.test i)).continuous.aestronglyMeasurable).symm
  have hpe : (∫ ω, (A.slice (t,v,X ω)).psi ∂ν) = A.Z Q t v := by
    rw [Z,← hQ, integral_map hX.aemeasurable hp.aestronglyMeasurable]
  refine ⟨hleft.sub hpsi,?_⟩
  change (∫ ω, ((∑ i, v i * A.values (w ω) i) - c) - (A.slice (t,v,X ω)).psi ∂ν) = _
  rw [integral_sub hleft hpsi,integral_sub hsum (integrable_const _),he,hpe,
    integral_const,probReal_univ,one_smul,dual,sub_right_comm]

variable {t : ℕ → Ioi (0:ℝ)} {T : ℝ} (ht : Tendsto (fun n => (t n).val) atTop (𝓝 0))
  (hb' : ∀ n, (t n).val ≤ T)

include hw hw₀ ht hb' in
/-- At fixed rank and ε the energy can be made arbitrarily close from
above to the initial potential budget. There is no initial entropy
assumption, no smoothing kernel and no truncation of the factor. -/
theorem frozen_entry (θ : ℕ → ι → ℝ) (hμ : A.U.Initial μ) {ε : ℝ} (hε : 0 < ε)
    (Q : ℕ → ProbabilityMeasure ℝ) (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (hQ : ∀ n, ν.map (X n) = (Q n : Measure ℝ))
    (hx : ∀ᵐ ω ∂ν, Tendsto (fun n => X n ω) atTop (𝓝 (w ω).1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      A.dual (Q n) (t n) ε (A.initial μ) (θ n) ≤
        (∫ z, A.U.U z.2 ∂(μ : Measure (ℝ × ℝ))) + δ := by
  let H (n : ℕ) (ω : Ω) :=
    A.trial ε (t n) (θ n) (w ω) (X n ω)
  let V (ω : Ω) := A.U.U (w ω).2
  have hV : Measurable (fun z : ℝ × ℝ => A.U.U z.2) :=
    A.U.measurable.comp measurable_snd
  have hiV : Integrable V ν :=
    (integrable_map_measure hV.aestronglyMeasurable hw.aemeasurable).mp
      (by rw [hw₀]; exact hμ.2)
  have heV : (∫ ω, V ω ∂ν) = ∫ z, A.U.U z.2 ∂(μ : Measure (ℝ × ℝ)) := by
    unfold V
    rw [← hw₀,integral_map hw.aemeasurable hV.aestronglyMeasurable]
  have hI : ∀ᵐ ω ∂ν, (w ω).2 ∈ Ici 0 :=
    ae_of_ae_map (p := fun z => z.2 ∈ Ici 0) hw.aemeasurable (by rw [hw₀]; exact hμ.1)
  have hH (n : ℕ) : Integrable (H n) ν ∧
      (∫ ω, H n ω ∂ν) = A.dual (Q n) (t n) ε (A.initial μ) (θ n) :=
    A.trial_integral μ ν w hw hw₀ ε (t n) (θ n) (Q n) _ (hX n) (hQ n)
  let R (n : ℕ) (ω : Ω) := max (H n ω - V ω) 0
  obtain ⟨C,hC⟩ := A.uniform_trial hε T
  have hm (n : ℕ) : AEStronglyMeasurable (R n) ν :=
    (((hH n).1.aestronglyMeasurable.sub hiV.aestronglyMeasurable).sup
      aestronglyMeasurable_const)
  have hb (n : ℕ) : ∀ᵐ ω ∂ν, ‖R n ω‖ ≤ max C 0 := by
    filter_upwards [hI] with ω hω
    have hu : 0 < V ω := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_add_of_nonneg_right hω)) (A.U.growth _ hω)
    have hw' : H n ω ≤ C := hC _ (hb' n) _ _ _
    rw [Real.norm_of_nonneg (show 0 ≤ R n ω from le_max_right _ _)]
    exact max_le_max (by linarith) le_rfl
  have ht : ∀ᵐ ω ∂ν, Tendsto (fun n => R n ω) atTop (𝓝 0) := by
    filter_upwards [hI,hx] with ω hω hxω
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le (le_max_right _ _),?_⟩
    intro a ha
    filter_upwards [A.trial_eventually hε ht (w ω) hω (fun n => X n ω) hxω ha] with n hn
    have hh : H n ω < V ω + a := hn _
    exact max_lt (by linarith) ha
  have hl := tendsto_integral_of_dominated_convergence (μ := ν) (F := R)
    (f := fun _ => (0 : ℝ)) (fun _ => max C 0) hm (integrable_const _) hb ht
  simp only [integral_const,smul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hδ)] with n hn
  have hiR : Integrable (R n) ν := Integrable.of_bound (hm n) _ (hb n)
  have hle : H n ≤ V + R n := fun ω => by
    change H n ω ≤ V ω + max (H n ω - V ω) 0
    linarith [le_max_left (H n ω - V ω) 0]
  have he := integral_mono (hH n).1 (hiV.add hiR) hle
  simp only [Pi.add_apply] at he
  rw [integral_add hiV hiR,heV,(hH n).2] at he
  exact he.trans (add_le_add le_rfl (le_of_lt hn))

include hw hw₀ ht hb' in
/-- Sequential entry estimate in (4.6). The parameter may be chosen at
the optimum, but convergence or even boundedness of the parameter
sequence is unnecessary. The moving moment need only be continuous at zero. -/
theorem entry (θ m : ℕ → ι → ℝ) (hm : Tendsto m atTop (𝓝 (A.initial μ)))
    (hμ : A.U.Initial μ) {ε : ℝ} (hε : 0 < ε)
    (Q : ℕ → ProbabilityMeasure ℝ) (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (hQ : ∀ n, ν.map (X n) = (Q n : Measure ℝ))
    (hx : ∀ᵐ ω ∂ν, Tendsto (fun n => X n ω) atTop (𝓝 (w ω).1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, A.dual (Q n) (t n) ε (m n) (θ n) ≤
      (∫ z, A.U.U z.2 ∂(μ : Measure (ℝ × ℝ))) + δ := by
  let f (z : ι → ℝ) := ∑ i, (z i - A.initial μ i)^2 / (2*(ε/2))
  have hf : Continuous f := by unfold f; fun_prop
  have htm : Tendsto (fun n => f (m n)) atTop (𝓝 0) := by
    have hz : f (A.initial μ) = 0 := by simp [f]
    rw [← hz]
    exact (hf.tendsto _).comp hm
  filter_upwards [A.frozen_entry μ ν w hw hw₀ ht hb' θ hμ (half_pos hε) Q X hX hQ hx (half_pos hδ),
    htm.eventually (gt_mem_nhds (half_pos hδ))] with n hn he
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Interval.square_penalty (half_pos hε) (m n i) (A.initial μ i) (θ n i))
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hs
  unfold dual at hn ⊢
  unfold f at he
  linarith only [hn,he,hs]

end Stage

end
end LSV.Calibration.CIR
