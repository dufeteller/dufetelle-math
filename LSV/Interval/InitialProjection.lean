/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.InitialLimit

/-!
# Direct projection of the original joint moments

The initial tests are evaluated under the original joint law, including
an atom. Only the price law moves to the small positive starting time.
The coupling of those prices with the original pair is used solely in
the proof of the energy bound.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section
namespace Start

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]
variable (S : Start P ι) (μ : ProbabilityMeasure (ℝ × ℝ))

def initial (i : ι) := ∫ w, S.test i w ∂(μ : Measure (ℝ × ℝ))

def parameter (ε : ℝ) (Q : ℕ → ProbabilityMeasure ℝ) (n : ℕ) :=
  (S.stage n).project (Q n) ε (S.initial μ)

theorem initial_moments {ε : ℝ} (hε : 0 < ε) (Q : ℕ → ProbabilityMeasure ℝ) (n : ℕ) :
    corrected ((S.stage n).raw (Q n)) ε (S.parameter μ ε Q n) = S.initial μ :=
  (S.stage n).project_spec _ hε _

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  (w : Ω → ℝ × ℝ) (hw : Measurable w)
  (hw₀ : ν.map w = (μ : Measure (ℝ × ℝ)))

include hw hw₀ in
theorem trial_integral {ε : ℝ} (hε : 0 < ε) (Q : ℕ → ProbabilityMeasure ℝ) (n : ℕ)
    (X : Ω → ℝ) (hX : Measurable X) (hQ : ν.map X = (Q n : Measure ℝ)) :
    let A := S.stage n
    let θ := S.parameter μ ε Q n
    let H := fun ω => A.trial ε θ (S.values (w ω)) (X ω)
    Integrable H ν ∧ (∫ ω, H ω ∂ν) = A.energy (Q n) ε θ := by
  intro A θ H
  have hi (i : ι) : Integrable (fun ω => θ i * S.test i (w ω)) ν := by
    apply Integrable.const_mul
    apply Integrable.of_bound ((S.test i).continuous.measurable.comp hw).aestronglyMeasurable
      ‖S.test i‖
    exact ae_of_all _ fun ω => (S.test i).norm_coe_le_norm _
  have hsum : Integrable (fun ω => ∑ i, θ i * S.test i (w ω)) ν :=
    integrable_finsetSum _ fun i _ => hi i
  have hpsi : Integrable (fun ω => A.psi θ (X ω)) ν :=
    (integrable_map_measure (A.psi_continuous θ).aestronglyMeasurable hX.aemeasurable).mp
      (by rw [hQ]; exact A.psi_integrable _ _)
  let c := ε / 2 * ∑ i, (θ i)^2
  have hleft : Integrable (fun ω => (∑ i, θ i * S.test i (w ω)) - c) ν :=
    hsum.sub (integrable_const _)
  have he : (∫ ω, ∑ i, θ i * S.test i (w ω) ∂ν) = ∑ i, θ i * S.initial μ i := by
    rw [integral_finsetSum _ fun i _ => hi i]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,initial, ← hw₀, integral_map hw.aemeasurable
      (S.test i).continuous.aestronglyMeasurable]
  have hpe : (∫ ω, A.psi θ (X ω) ∂ν) = ∫ x, A.psi θ x ∂(Q n : Measure ℝ) := by
    rw [← hQ, integral_map hX.aemeasurable (A.psi_continuous θ).aestronglyMeasurable]
  refine ⟨hleft.sub hpsi,?_⟩
  have hp : corrected (A.raw (Q n)) ε θ = S.initial μ := S.initial_moments μ hε Q n
  change (∫ ω, ((∑ i, θ i * S.test i (w ω)) - c) - A.psi θ (X ω) ∂ν) = _
  rw [integral_sub hleft hpsi,integral_sub hsum (integrable_const _),he,hpe,
    integral_const,probReal_univ,one_smul,A.dual_identity,hp,Family.potential]
  unfold c
  ring

include hw hw₀ in
/-- At fixed rank and ε the energy can be made arbitrarily close from
above to the initial potential budget. There is no initial entropy
assumption, no smoothing kernel and no truncation of the factor. -/
theorem energy_eventually (hμ : P.Initial μ) {ε : ℝ} (hε : 0 < ε)
    (Q : ℕ → ProbabilityMeasure ℝ) (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (hQ : ∀ n, ν.map (X n) = (Q n : Measure ℝ))
    (hx : ∀ᵐ ω ∂ν, Tendsto (fun n => X n ω) atTop (𝓝 (w ω).1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      (S.stage n).energy (Q n) ε (S.parameter μ ε Q n) ≤
        S.L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + δ := by
  let H (n : ℕ) (ω : Ω) :=
    (S.stage n).trial ε (S.parameter μ ε Q n) (S.values (w ω)) (X n ω)
  let V (ω : Ω) := S.L * P.U (0,(w ω).2)
  have hV : Measurable (fun z : ℝ × ℝ => P.U (0,z.2)) :=
    P.mU.comp (measurable_const.prodMk measurable_snd)
  have hiV : Integrable V ν :=
    ((integrable_map_measure hV.aestronglyMeasurable hw.aemeasurable).mp
      (by rw [hw₀]; exact hμ.2.2)).const_mul _
  have heV : (∫ ω, V ω ∂ν) = S.L * ∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ)) := by
    unfold V
    rw [integral_const_mul,← hw₀,integral_map hw.aemeasurable hV.aestronglyMeasurable]
  have hI : ∀ᵐ ω ∂ν, (w ω).2 ∈ d.I :=
    ae_of_ae_map (p := fun z => z.2 ∈ d.I) hw.aemeasurable (by rw [hw₀]; exact hμ.1)
  have hH (n : ℕ) : Integrable (H n) ν ∧
      (∫ ω, H n ω ∂ν) = (S.stage n).energy (Q n) ε (S.parameter μ ε Q n) :=
    S.trial_integral μ ν w hw hw₀ hε Q n _ (hX n) (hQ n)
  let R (n : ℕ) (ω : Ω) := max (H n ω - V ω) 0
  obtain ⟨C,hC⟩ := S.uniform_trial hε
  have hm (n : ℕ) : AEStronglyMeasurable (R n) ν :=
    (((hH n).1.aestronglyMeasurable.sub hiV.aestronglyMeasurable).sup
      aestronglyMeasurable_const)
  have hb (n : ℕ) : ∀ᵐ ω ∂ν, ‖R n ω‖ ≤ max C 0 := by
    filter_upwards [hI] with ω hω
    have hu : 0 < V ω := mul_pos S.hL (P.pos ⟨le_rfl,d.T_pos.le⟩ hω)
    have hw' : H n ω ≤ C := hC _ _ _ _
    rw [Real.norm_of_nonneg (show 0 ≤ R n ω from le_max_right _ _)]
    exact max_le_max (by linarith) le_rfl
  have ht : ∀ᵐ ω ∂ν, Tendsto (fun n => R n ω) atTop (𝓝 0) := by
    filter_upwards [hI,hx] with ω hω hxω
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le (le_max_right _ _),?_⟩
    intro a ha
    filter_upwards [S.trial_eventually hε (w ω) hω (fun n => X n ω) hxω ha] with n hn
    have hh : H n ω < V ω + a := hn _
    exact max_lt (by linarith) ha
  have hl := tendsto_integral_of_dominated_convergence (μ := ν) (F := R)
    (f := fun _ => (0 : ℝ)) (fun _ => max C 0) hm (integrable_const _) hb ht
  simp only [integral_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hδ)] with n hn
  have hiR : Integrable (R n) ν := Integrable.of_bound (hm n) _ (hb n)
  have hle : H n ≤ V + R n := fun ω => by
    change H n ω ≤ V ω + max (H n ω - V ω) 0
    linarith [le_max_left (H n ω - V ω) 0]
  have he := integral_mono (hH n).1 (hiV.add hiR) hle
  simp only [Pi.add_apply] at he
  rw [integral_add hiV hiR,heV,(hH n).2] at he
  exact he.trans (add_le_add le_rfl (le_of_lt hn))

end Start
end
end LSV.Interval
