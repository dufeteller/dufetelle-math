/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import LSV.Calibration.V5.BandBudget

/-!
# Uniform estimate down to the initial singular law

The entry date can depend on rank. The bound cannot: its only inputs
are the original data, the chosen scale and the scalar score.
-/

open MeasureTheory Set Real Filter
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


def ScoreData.cap {Q : ℝ → ProbabilityMeasure ℝ} {B : Bounds P D}
    (Y : ScoreData B Q) (H : Target d) (L : ℝ) (μ : ProbabilityMeasure (ℝ × ℝ)) :=
  exp (2*P.C*d.T) * (L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + 1 + P.offset +
    ∫ t in Icc 0 d.T, Y.forcing H t)

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {ε : ℝ} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {A : Stage P ι}

namespace Stage.Projection
variable (J : Projection A Z ε) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (h : Dissipates Y H A.L) (hε : 0 < ε) (eq : PriceEquation d.a d.T Z.Q)
  (hμ : P.Initial μ) {m : ℝ → ι → ℝ} (hm : Continuous m) (h₀ : m 0 = A.initial μ)

def spent (m : ℝ → ι → ℝ) (s : ℝ) :=
  if ht : s ∈ Ioc 0 d.T then
    (A.atTime ⟨s,ht⟩).drain φ (J.θ (⟨s,ht⟩,m s)) (Z.Q s) else 0

theorem spent_nonneg (m : ℝ → ι → ℝ) (s : ℝ) : 0 ≤ J.spent φ m s := by
  unfold spent
  split
  · exact Stage.drain_nonneg _ _ _ _
  · exact le_rfl

include h hε hφ eq in
theorem prefix_budget {b : ℝ} (hb : b ∈ Ioc 0 d.T) (hs : J.Solves φ m b)
    {a : ℝ} (ha : 0 < a) (hab : a ≤ b) (hm : Continuous m)
    (he : J.energy m ⟨a,ha,hab.trans hb.2⟩ ≤
      A.L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + 1) :
    let t : Ioc (0:ℝ) d.T := ⟨b,hb⟩
    let v := J.θ (t,m b)
    IntegrableOn (J.spent φ m) (Icc a b) ∧
    A.L/2 * (A.atTime t).budget v (Z.Q b) P.U + ε/2 * ∑ i, (v i)^2 +
      (∫ s in Ioc a b, J.spent φ m s) ≤ Y.cap H A.L μ := by
  let W : Band P ι := ⟨A,h.large,a,ha,hab.trans hb.2⟩
  have hw : b ∈ Icc W.τ d.T := ⟨hab,hb.2⟩
  have hw' : a ∈ Icc W.τ d.T := ⟨le_rfl,hab.trans hb.2⟩
  have hp : EqOn (J.spent φ m) (W.drain J φ m) (Icc a b) := by
    intro s h'
    have ht : s ∈ Ioc 0 d.T := ⟨ha.trans_le h'.1,h'.2.trans hb.2⟩
    simp only [spent,ht,dite_true,Band.drain,Band.optimizer,Band.family,
      W.date_eq (show s ∈ Icc W.τ d.T from ⟨h'.1,ht.2⟩)]
    rfl
  obtain ⟨hi,hb'⟩ := W.discounted J φ hφ h hε eq hm hw hs
  have hl := W.lower J h m b hw
  have hr : (∫ s in Ioc a b, Y.forcing H s) ≤ ∫ s in Icc 0 d.T, Y.forcing H s :=
    setIntegral_mono_set (Y.integrable H) (ae_of_all _ (Y.nonneg H))
      (Eventually.of_forall fun _ hx => ⟨ha.le.trans hx.1.le,hx.2.trans hb.2⟩)
  have hc : W.energy J m a ≤
      A.L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + 1 + P.offset := by
    rw [Band.energy,W.date_eq hw']
    exact add_le_add_left he _
  refine ⟨hi.congr_fun hp.symm measurableSet_Icc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc (hp.mono Ioc_subset_Icc_self)]
  dsimp only [Band.optimizer,Band.family] at hl
  rw [W.date_eq hw] at hl
  refine (add_le_add_left hl _).trans (hb'.trans ?_)
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb.2
    (mul_nonneg (by norm_num) P.C_pos.le))) (add_le_add hc hr)
    (add_nonneg (W.energy_nonneg J h hε m a hw') (integral_nonneg (Y.nonneg H))) (exp_pos _).le

include h hε hφ eq hm h₀ hμ in
theorem initial_budget {b : ℝ} (hb : b ∈ Ioc 0 d.T) (hs : J.Solves φ m b) :
    let t : Ioc (0:ℝ) d.T := ⟨b,hb⟩
    let v := J.θ (t,m b)
    IntegrableOn (J.spent φ m) (Ioc 0 b) ∧
    A.L/2 * (A.atTime t).budget v (Z.Q b) P.U + ε/2 * ∑ i, (v i)^2 +
      (∫ s in Ioc 0 b, J.spent φ m s) ≤ Y.cap H A.L μ := by
  obtain ⟨η,hη,he⟩ := J.entry hε hm h₀ hμ zero_lt_one
  let a (n : ℕ) := min b η / (n+1:ℝ)
  have hp (n : ℕ) : 0 < a n := div_pos (lt_min hb.1 hη) (by positivity)
  have hu (n : ℕ) : a n ≤ min b η :=
    div_le_self (lt_min hb.1 hη).le (by simp)
  have ht (n : ℕ) := (hu n).trans (min_le_left _ _)
  have hlim : Tendsto a atTop (nhds 0) := by
    simpa only [a,mul_zero,mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (min b η)
  have hi (n : ℕ) := J.prefix_budget φ hφ h hε eq hb hs (hp n) (ht n) hm
    (he ⟨a n,hp n,(ht n).trans hb.2⟩ ((hu n).trans (min_le_right _ _)))
  let f := J.spent φ m
  have hf (s : ℝ) : 0 ≤ f s := J.spent_nonneg φ m s
  have hj : IntegrableOn f (Ioc 0 b) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
      (fun n => (hi n).1.mono_set Ioc_subset_Icc_self) hlim (I := Y.cap H A.L μ) ?_
    refine Eventually.of_forall fun n => ?_
    simp_rw [Real.norm_of_nonneg (hf _)]
    have hU := (A.atTime ⟨b,hb⟩).budget_nonneg (Z.Q b) (J.θ (⟨b,hb⟩,m b))
      (f := P.U) (fun y hy => zero_le_one.trans (P.lower _ (Ioc_subset_Icc_self hb) _ hy))
    exact (le_add_of_nonneg_left (add_nonneg (mul_nonneg (half_pos A.positive).le hU)
      (mul_nonneg (half_pos hε).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)))).trans (hi n).2
  have hconv : Tendsto (fun n => ∫ s in Ioc (a n) b, f s) atTop
      (nhds (∫ s in Ioc 0 b, f s)) := by
    have hu := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 b))
      (F := fun n => (Ioc (a n) b).indicator f) (f := f) (fun s => ‖f s‖)
      (fun n => (hj.indicator measurableSet_Ioc).aestronglyMeasurable) hj.norm
      (fun n => ae_of_all _ fun s => norm_indicator_le_norm_self _ _) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h'
        apply tendsto_const_nhds.congr'
        filter_upwards [hlim.eventually (gt_mem_nhds h'.1)] with n hn
        exact (indicator_of_mem (show s ∈ Ioc (a n) b from ⟨hn,h'.2⟩) f).symm)
    apply hu.congr' (Eventually.of_forall fun n => ?_)
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset
      (Ioc_subset_Ioc_left (hp n).le)]
  exact ⟨hj,le_of_tendsto (hconv.const_add _) (Eventually.of_forall fun n => (hi n).2)⟩

end Stage.Projection
end
end LSV.Calibration.V5
