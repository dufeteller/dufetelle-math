/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationTests

/-!
# Smooth tensor cutoffs determine a signed function on the price strip
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

variable {T R t x y : ℝ}

open Tensor (Regular)
variable {η ψ u : ℝ → ℝ} {a b : ℝ}


def square (u v : ℝ → ℝ) (z : Site) := (u z.1*v z.2)^2

theorem separation {β : Measure Site} {g : Site → ℝ} (hi : Integrable g β)
    (h : ∀ u v : ℝ → ℝ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      (∫ z, square u v z * g z ∂β) = 0) : g =ᵐ[β] 0 := by
  refine rectangles hi fun a b c d => ?_
  let E := Ioo (a:ℝ) b ×ˢ Ioo (c:ℝ) d
  let k (n : ℕ) := square (mask a b n) (mask c d n)
  rw [← integral_indicator (show MeasurableSet E from measurableSet_Ioo.prod measurableSet_Ioo)]
  have he : Tendsto (fun n => ∫ z, k n z * g z ∂β) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (h _ _ (mask_smooth a b n) (mask_smooth c d n)).symm
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
    (fun n => ?_) hi.norm (fun n => ?_) ?_) he
  · have hm : Measurable (k n) :=
      (((mask_smooth a b n).continuous.measurable.comp measurable_fst).mul
      ((mask_smooth c d n).continuous.measurable.comp measurable_snd)).pow_const _
    exact hm.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    have h₁ := mask_range a b n z.1
    have h₂ := mask_range c d n z.2
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ k n z from sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (mul_nonneg h₁.1 h₂.1)
        ((mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2))
  refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
  by_cases hx : z.1 ∈ Ioo (a:ℝ) b
  · by_cases hy : z.2 ∈ Ioo (c:ℝ) d
    · filter_upwards [mask_eventually hx,mask_eventually hy] with n hn hm
      simp [indicator_of_mem (show z ∈ E from ⟨hx,hy⟩),k,square,hn,hm]
    exact Eventually.of_forall fun n => by
      simp [indicator_of_notMem (show z ∉ E from fun h => hy h.2),k,square,mask_outside hy]
  exact Eventually.of_forall fun n => by
    simp [indicator_of_notMem (show z ∉ E from fun h => hx h.1),k,square,mask_outside hx]

theorem mask_support (a b : ℝ) (n : ℕ) : tsupport (mask a b n) ⊆ Icc a b :=
  closure_minimal (fun _ hx => Ioo_subset_Icc_self (by_contra fun hn =>
    hx (mask_outside hn n))) isClosed_Icc

theorem mask_regular (a b : ℝ) (n : ℕ) : Regular (mask a b n) :=
  ⟨mask_smooth a b n,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (mask_support a b n)⟩

namespace Window
variable {v : ℝ → ℝ}

def refineBy (W : Window T R a) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    Window T R a :=
  ⟨fun t => W.time t*u t,fun x => W.space x*v x,W.pos,W.horizon,
    ⟨W.ht.1.mul hu,W.ht.2.mul_right⟩,⟨W.hx.1.mul hv,W.hx.2.mul_right⟩,
    tsupport_mul_subset_left.trans W.st,tsupport_mul_subset_left.trans W.sx⟩

def margin (k : ℕ) := 1/((k:ℝ)+1)

theorem margin_pos (k : ℕ) : 0 < margin k := by unfold margin; positivity

def exhaust (hT : 0 < T) (k n : ℕ) : Window T k (margin k) :=
  ⟨mask (2*margin k) (T-margin k) n,mask (-(k:ℝ)) k n,margin_pos k,hT,
    mask_regular _ _ _,mask_regular _ _ _,(mask_support _ _ _).trans (fun x hx =>
      ⟨lt_of_lt_of_le (by linarith [margin_pos k]) hx.1,
        lt_of_le_of_lt hx.2 (by linarith [margin_pos k])⟩),mask_support _ _ _⟩

theorem cover (hT : 0 < T) (ht : t ∈ Ioo 0 T) (x : ℝ) :
    ∃ k n, (exhaust hT k n).time t = 1 ∧ (exhaust hT k n).space x = 1 := by
  have ha := ht.1
  have hb := sub_pos.mpr ht.2
  obtain ⟨k,hk⟩ := exists_nat_gt (max |x| (max (2/t) (1/(T-t))))
  obtain ⟨hx,h₁,h₂⟩ := (show |x| < (k:ℝ) ∧ 2/t < (k:ℝ) ∧ 1/(T-t) < (k:ℝ) by
    simpa only [max_lt_iff] using hk)
  have he : t ∈ Ioo (2*margin k) (T-margin k) := by
    unfold margin
    rw [mem_Ioo,← mul_div_assoc,mul_one,lt_sub_comm,div_lt_iff₀ (by positivity),
      div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith [(div_lt_iff₀ ha).mp h₁,(div_lt_iff₀ hb).mp h₂]
  exact ⟨k,((mask_eventually he).and (mask_eventually
    (show x ∈ Ioo (-(k:ℝ)) k from abs_lt.mp hx))).exists⟩

end Window


end Compensation

end
end LSV.Calibration.CIR
