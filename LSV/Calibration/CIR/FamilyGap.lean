/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TranslationStrip

/-!
# An integrated translation modulus uniform over all regularized laws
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

open Quadratic.Construction (Admissible incrementScale incrementScale_pos ballConstant variationCapFor uniform_toll)
variable (hm : P.ν ≤ m) (hm₁ : 1 ≤ (m:ℝ)) (hN : F.Bounded)


abbrev gap (n : ℕ) := (F.U n).gap

include hi hm hm₁ hN

theorem axis_small {ε : ℝ} (hε : 0 < ε) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ ∀ v, Admissible r s v →
      ∀ n, (∫ t, F.gap n v t ∂(D.model P).clock) < ε := by
  obtain ⟨C,_,hC⟩ := hN
  obtain ⟨J,_,hJ⟩ := uniform_toll (N := 2) (m := m) D P (by norm_num) (by norm_num; exact_mod_cast hm₁)
  obtain ⟨δ,hδ,hd⟩ := exists_between (lt_min D.pos (show 0 < ε/8 by positivity))
  obtain ⟨hd',hd''⟩ := lt_min_iff.mp hd
  let η := ε/(8*D.T)
  have ht := D.pos
  have hη : 0 < η := by unfold η; positivity
  have he : D.T*(η+η) = ε/4 := by unfold η; field_simp; ring
  obtain ⟨R,hR,htail⟩ := F.price_tail hη
  obtain ⟨b,B,hb,hB,hq⟩ := F.strips hδ (R+2+1)
  let A := (δ^m*b)⁻¹*(D.T*ballConstant P D.T m+variationCapFor reg P μ m D.T C J)
  let H (r : ℝ) := 2*δ + (3*B*(2+2*(R+2))*(A*r^P.ν)+D.T*(η+η))
  have hh : Continuous H := by
    have := P.positive
    unfold H
    fun_prop (disch := first | positivity | exact Or.inr P.positive.le)
  have he' : H 0 < ε := by
    simp only [H,he,Real.zero_rpow P.positive.ne',mul_zero,zero_add]
    linarith
  have hf : ∀ᶠ r in 𝓝[>] (0:ℝ), H r < ε :=
    hh.continuousWithinAt.eventually (gt_mem_nhds he')
  obtain ⟨r,hr',hr⟩ := (hf.and self_mem_nhdsWithin).exists
  change 0 < r at hr
  have hs : 0 < r^P.ν := by positivity
  refine ⟨r,r^P.ν,hr,hs,?_⟩
  intro v hv n
  let S : Strip (D.withTarget (F.target n)) := ⟨δ,hδ,hd',R+2+1,by positivity⟩
  have hvq (z : ℝ × ℝ) (hz : z ∈ S.box) : (F.U n).F.q.q z ∈ Icc b B :=
    hq n _ hz.1 _ (abs_le.mpr hz.2)
  obtain ⟨hc,hu⟩ := (F.U n).translation_budget (S := S) hm hr hi
    (hJ _ (F.same n) _) (hC n) hb (fun z hz => (hvq z hz).1)
  have hg := (F.U n).gap_strip (S := S) (R := R) le_rfl hR hr hs hB
    (fun z hz => (hvq z hz).2) hu hc hv hη (htail n)
  exact ((F.U n).gap_full S v).trans_lt ((add_le_add le_rfl hg.upper).trans_lt hr')

theorem gap_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ n, (∫ t, F.gap n v t ∂(D.model P).clock) < ε := by
  obtain ⟨r,s,hr,hs,h⟩ := F.axis_small hi hm hm₁ hN (half_pos hε)
  have hx : Tendsto (fun v : ℝ × ℝ => |v.1|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_fst (X := ℝ) (Y := ℝ)).abs.continuousAt.tendsto (x := 0)
  have hy : Tendsto (fun v : ℝ × ℝ => |v.2|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_snd (X := ℝ) (Y := ℝ)).abs.continuousAt.tendsto (x := 0)
  filter_upwards [hx.eventually (gt_mem_nhds zero_lt_one),
    hx.eventually (gt_mem_nhds (show 0 < s^2 by positivity)),
    hx.eventually (gt_mem_nhds (incrementScale_pos hr hs)),
    hy.eventually (gt_mem_nhds (mul_pos hr hs))] with v h₁ h₂ h₃ h₄ n
  have h₅ := h (|v.1|,0) (.inl ⟨rfl,⟨abs_nonneg _,le_of_lt h₁⟩,le_of_lt h₂,le_of_lt h₃⟩) n
  have h₆ := h (0,|v.2|) (.inr ⟨rfl,abs_nonneg _,le_of_lt h₄⟩) n
  have hu := (F.U n).gap_clock (|v.1|,0)
  have hw := (F.U n).gap_clock (0,|v.2|)
  refine (integral_mono_ae ((F.U n).gap_clock v) (hu.fun_add hw)
    ((F.U n).good_times.mono fun _ ht => (F.U n).gap_coordinates v ht)).trans_lt ?_
  rw [integral_add hu hw]
  exact (add_lt_add h₅ h₆).trans_eq (add_halves _)

end Family

end Regularization

end
end LSV.Calibration.CIR
