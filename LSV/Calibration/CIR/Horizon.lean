/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InitialDiscount

/-!
# Measurable averaging and a rank-independent estimate up to the terminal date
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

def Market.terminal (D : Market) : D.Time := ⟨D.T,D.pos,le_rfl⟩

def Market.ceiling (D : Market) (P : Parameters) (U : Potential)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (m : ℕ) (k δ : ℝ) (r : ℝ → ℝ) :=
  let H := |D.allowance P U μ m k r|
  2*H + H/δ

namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ) (u : ℝ → ι → ℝ)

def average (f : J.D.Time × ℝ → ℝ) :=
  J.extend (fun s => ∫ x, f (s,x) ∂(J.Z.Q s : Measure ℝ))

omit [Fintype ι] in
theorem average_measurable (hQ : V5.PriceEquation J.D.a J.D.T J.Z.Q)
    {f : J.D.Time × ℝ → ℝ} (hf : Measurable f) : Measurable (J.average f) := by
  let t (s : ℝ) : J.D.Time := if h : s ∈ Ioc 0 J.D.T then ⟨s,h⟩ else J.D.terminal
  have ht : Measurable t :=
    (measurable_id (α := J.D.Time)).dite measurable_const measurableSet_Ioc
  have hm := scalar_narrow_pairing_measurable J.Z.Q hQ.1
    (fun z => f (t z.1,z.2)) (hf.comp ((ht.comp measurable_fst).prodMk measurable_snd))
  have he : J.average f = (Ioc 0 J.D.T).indicator
      (fun s => ∫ x, f (t s,x) ∂(J.Z.Q s : Measure ℝ)) := by
    funext s
    by_cases h : s ∈ Ioc 0 J.D.T
    · simp only [average,extend,t,dite_eq_left h,indicator_of_mem h]
    · simp only [average,extend,dite_eq_right h,indicator_of_notMem h]
  rw [he]
  exact hm.measurable.indicator measurableSet_Ioc

omit [Fintype ι] in
theorem average_nonneg {f : J.D.Time × ℝ → ℝ} (hf : ∀ z, 0 ≤ f z) (s : ℝ) :
    0 ≤ J.average f s := by
  unfold average extend
  split
  · exact integral_nonneg (fun _ => hf _)
  · exact le_rfl

theorem horizon (hQ : V5.PriceEquation J.D.a J.D.T J.Z.Q) (hu : Continuous u)
    (hs : J.Solves u J.D.T) (h₀ : u 0 = J.A.initial μ) (hμ : J.A.U.Initial μ)
    {k δ : ℝ} {r g : ℝ → ℝ} (hk : 0 ≤ k) (hδ : 0 < δ)
    (hr : IntegrableOn r (Ioc 0 J.D.T)) (mg : Measurable g) (hg : ∀ s, 0 ≤ g s)
    (h : ∀ᵐ s ∂volume.restrict (Ioc 0 J.D.T), ∀ ht : s ∈ Ioc 0 J.D.T,
      J.flux u ⟨s,ht⟩ + δ*g s ≤ k * J.spending u ⟨s,ht⟩ + r s) :
    IntegrableOn g (Ioc 0 J.D.T) ∧
    ∀ t : J.D.Time, J.stock u t + (∫ s in Ioc 0 J.D.T, g s) ≤
      J.D.ceiling J.A.P J.A.U μ J.m k δ r := by
  have hh := J.initial_discount u hQ hu hs hk hr (measurable_const.mul mg)
    (fun s => mul_nonneg hδ.le (hg s)) h h₀ hμ
  let K := J.D.allowance J.A.P J.A.U μ J.m k r
  have hpos (t : J.D.Time) : 0 ≤ J.stock u t/2 :=
    div_nonneg ((J.stock_bounds u t).1.trans (J.stock_bounds u t).2.1) two_pos.le
  obtain ⟨hi,hl⟩ := hh J.D.terminal
  have hi' : IntegrableOn (fun s => δ*g s) (Ioc 0 J.D.T) := hi
  refine ⟨?_,fun t => ?_⟩
  · simpa only [IntegrableOn,← mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul] using hi'.const_mul δ⁻¹
  have h₁ : J.stock u t/2 ≤ K := (le_add_of_nonneg_right
    (integral_nonneg (fun s => mul_nonneg hδ.le (hg s)))).trans (hh t).2
  have h₂ : (∫ s in Ioc 0 J.D.T, g s) ≤ |K|/δ := by
    rw [le_div_iff₀ hδ,mul_comm,← integral_const_mul]
    exact (le_add_of_nonneg_left (hpos J.D.terminal)).trans (hl.trans (le_abs_self K))
  exact add_le_add (by linarith only [h₁,le_abs_self K] : J.stock u t ≤ 2*|K|) h₂

end Scheme

end
end LSV.Calibration.CIR
