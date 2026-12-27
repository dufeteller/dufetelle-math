/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PowerEvolution
import LSV.Calibration.V5.JointLaw
import LSV.Calibration.V5.TestCore

/-!
# One sequence for all times, cylinder tests and admissible score exponents
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}

def tests (φ : ℕ → smoothCompactTests) (n : ℕ) (i : Fin (n+1)) := φ i.val

def penalty (n : ℕ) := 1 / ((n:ℝ) + 1)

theorem penalty_pos (n : ℕ) : 0 < penalty n := by unfold penalty; positivity

theorem penalty_tends : Tendsto penalty atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

structure Sequence {Z : Coupling d μ Ω} (H : Target d)
    (Y : ScoreData B Z.Q) (φ : ℕ → smoothCompactTests) where
  L : ℝ
  large : (P.rate + 4*P.alpha)*d.T^2 ≤ L
  eq : PriceEquation d.a d.T Z.Q
  initial : P.Initial μ
  A : ∀ n : ℕ, Stage P (Fin (n+1))
  test : ∀ n, (A n).test = fun i => boundedTest (tests φ n i)
  weight : ∀ n, (A n).L = L
  J : ∀ n, (A n).Projection Z (penalty n)
  m : ∀ n : ℕ, ℝ → Fin (n+1) → ℝ
  continuous : ∀ n, Continuous (m n)
  start : ∀ n, m n 0 = (A n).initial μ
  solves : ∀ n, (J n).Solves (tests φ n) (m n) d.T
  estimate : ∀ n, ∀ t : Ioc (0:ℝ) d.T, let v := (J n).θ (t,m n t)
    IntegrableOn ((J n).spent (tests φ n) (m n)) (Ioc 0 t.val) ∧
    L/2 * ((A n).atTime t).budget v (Z.Q t) P.U + penalty n/2 * ∑ i, (v i)^2 +
      (∫ s in Ioc 0 t.val, (J n).spent (tests φ n) (m n) s) ≤ Y.cap H L μ
  slice_powers : ∀ {r : ℝ}, B.Allows r → ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    Integrable (fun x => (A n).powerMean (tests φ n) r Y.S ((J n).sample (m n) (t,x)))
      (Z.Q t : Measure ℝ)
  powers : ∀ {r : ℝ}, B.Allows r → ∃ C : ℝ, ∀ n,
    IntegrableOn ((J n).powers (tests φ n) (m n) r Y.S) (Ioc 0 d.T) ∧
    (∫ s in Ioc 0 d.T, (J n).powers (tests φ n) (m n) r Y.S s) ≤ C

theorem sequence_exists_large (H : Target d) (Y : ScoreData B Z.Q)
    (hμ : P.Initial μ) (eq : PriceEquation d.a d.T Z.Q) (φ : ℕ → smoothCompactTests) (L₀ : ℝ) :
    ∃ F : Sequence H Y φ, L₀ ≤ F.L := by
  obtain ⟨L₁,_,k⟩ := finite_rank_global H B hμ Z eq Y
  obtain ⟨L₂,_,ℓ⟩ := Y.uniform_powers H eq hμ
  obtain ⟨L₃,_,hb⟩ := Y.power_budget H
  let L := max L₀ (max L₁ (max L₂ L₃))
  have hmax : max L₁ (max L₂ L₃) ≤ L := le_max_right _ _
  have hl : max L₂ L₃ ≤ L := (le_max_right _ _).trans hmax
  obtain ⟨hL,h⟩ := k L ((le_max_left _ _).trans hmax)
  let A (n : ℕ) := finiteStage P (tests φ n) L hL
  choose J m hm h₀ hs he using fun n => h _ (tests φ n) _ (penalty_pos n)
  refine ⟨⟨L,hL,eq,hμ,A,fun _ => rfl,fun _ => rfl,J,m,hm,h₀,hs,he,?_,?_⟩,le_max_left _ _⟩
  · intro r hr n
    obtain ⟨_,_,hh⟩ := hb hr
    have ha : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), t ∈ Ioc 0 d.T := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [hh,ha] with t ht h
    simp only [Stage.Projection.sample,Stage.Projection.parameter,Data.date_of_mem h]
    exact (ht ((A n).atTime ⟨t,h⟩) (tests φ n) rfl rfl ((le_max_right _ _).trans hl)
        ((J n).θ (⟨t,h⟩,m n t))).1
  intro r hr
  obtain ⟨C,hC⟩ := ℓ L ((le_max_left _ _).trans hl) hr
  exact ⟨C,fun n => hC (A n) (tests φ n) rfl rfl _ (penalty_pos n) (J n) (m n)
    (hm n) (h₀ n) (hs n)⟩

theorem sequence_exists (H : Target d) (Y : ScoreData B Z.Q)
    (hμ : P.Initial μ) (eq : PriceEquation d.a d.T Z.Q) (φ : ℕ → smoothCompactTests) :
    Nonempty (Sequence H Y φ) := by
  obtain ⟨F,_⟩ := sequence_exists_large H Y hμ eq φ 0
  exact ⟨F⟩

namespace Sequence
variable (F : Sequence H Y φ)

def limitBound := Y.cap H F.L μ

theorem positive : 0 < F.L := (F.weight 0).symm ▸ (F.A 0).positive

def law (n : ℕ) (s : ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  if ht : s ∈ Ioc 0 d.T then
    ((F.A n).atTime ⟨s,ht⟩).joint (Z.Q s) ((F.J n).θ (⟨s,ht⟩,F.m n s)) else μ

theorem scale (n : ℕ) : (P.rate + 4*P.alpha)*d.T^2 ≤ (F.A n).L :=
  F.large.trans_eq (F.weight n).symm

def spend (n : ℕ) := (F.J n).spent (tests φ n) (F.m n)

theorem split_bound (n : ℕ) (t : Ioc (0:ℝ) d.T) :
    let v := (F.J n).θ (t,F.m n t)
    ((F.A n).atTime t).budget v (Z.Q t) P.U ≤ F.limitBound / (F.L/2) ∧
    penalty n/2 * ∑ i, (v i)^2 ≤ F.limitBound ∧
    (∫ s in Ioc 0 t.val, F.spend n s) ≤ F.limitBound := by
  intro v
  have he := (F.estimate n t).2
  have hp := ((F.A n).atTime t).budget_nonneg (Z.Q t) v (f := P.U)
    (fun y hy => zero_le_one.trans (P.lower _ (Ioc_subset_Icc_self t.property) _ hy))
  have hg := integral_nonneg (f := F.spend n) (μ := volume.restrict (Ioc 0 t.val))
    ((F.J n).spent_nonneg (tests φ n) (F.m n))
  have h₁ := mul_nonneg (half_pos F.positive).le hp
  have h₂ := mul_nonneg (half_pos (penalty_pos n)).le
    (Finset.sum_nonneg (s := Finset.univ) (f := fun i => (v i)^2) fun _ _ => sq_nonneg _)
  exact ⟨(le_div_iff₀' (half_pos F.positive)).mpr
    (((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right hg)).trans he),
    ((le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right hg)).trans he,
    (le_add_of_nonneg_left (add_nonneg h₁ h₂)).trans he⟩

theorem total_spend (n : ℕ) : IntegrableOn (F.spend n) (Ioc 0 d.T) ∧
    (∫ s in Ioc 0 d.T, F.spend n s) ≤ F.limitBound :=
  let t : Ioc (0:ℝ) d.T := ⟨d.T,d.T_pos,le_rfl⟩
  ⟨(F.estimate n t).1,(F.split_bound n t).2.2⟩

theorem compact_laws : ∃ K : Set (ProbabilityMeasure (ℝ × ℝ)), IsCompact K ∧
    (∀ ν ∈ K, d.Lives ν) ∧ ∀ n t, F.law n t ∈ K := by
  obtain ⟨K,hK,hs,hl⟩ := P.compact_laws F.eq.1.continuousOn (F.limitBound / (F.L/2))
  refine ⟨insert μ K,hK.insert μ,?_,fun n t => ?_⟩
  · intro ν hν
    rcases hν with h | hν
    · rw [h]; exact F.initial.1
    exact hl _ hν
  unfold law
  split
  next ht =>
    apply mem_insert_of_mem
    apply hs
    let s : Ioc (0:ℝ) d.T := ⟨t,ht⟩
    let v := (F.J n).θ (s,F.m n t)
    have h := ((F.A n).atTime s).joint_potential (Z.Q t) v (F.scale n)
    exact ⟨Stage.joint_lives _ _ _,t,Ioc_subset_Icc_self ht,Stage.joint_fst _ _ _,
      h.1,h.2.trans_le (F.split_bound n s).1⟩
  exact mem_insert _ _

def error (n : ℕ) := √(2 * penalty n * F.limitBound)

theorem error_tends : Tendsto F.error atTop (𝓝 0) := by
  unfold error
  simpa only [zero_mul,mul_zero,sqrt_zero] using
    ((penalty_tends.const_mul 2).mul_const F.limitBound).sqrt

theorem balance (n : ℕ) (i : Fin (n+1)) {s : ℝ} (hs : s ∈ Icc 0 d.T) :
    |Tests.value (φ i.val) (F.law n s) - F.m n s i| ≤ F.error n := by
  rcases hs.1.eq_or_lt with h | h
  · subst s
    rw [F.start,Stage.initial,F.test,law,dite_eq_right (by simp)]
    change |Tests.value (φ i.val) μ - Tests.value (φ i.val) μ| ≤ _
    rw [sub_self,abs_zero]
    exact sqrt_nonneg _
  let t : Ioc (0:ℝ) d.T := ⟨s,h,hs.2⟩
  let v := (F.J n).θ (t,F.m n s)
  have he : Tests.value (φ i.val) (F.law n s) + penalty n*v i = F.m n s i := by
    have hu := ((F.A n).atTime t).joint_moment (Z.Q s) v i
    change (∫ w, (F.A n).test i w ∂_) = _ at hu
    rw [F.test] at hu
    rw [law,dite_eq_left (show s ∈ Ioc 0 d.T from t.property)]
    exact (congrArg (· + penalty n*v i) hu).trans
      (congrFun ((F.J n).corrected (t,F.m n s)) i)
  have hn := penalty_pos n
  have hv := (F.split_bound n t).2.1
  have hsqi : (v i)^2 ≤ ∑ j, (v j)^2 :=
    Finset.single_le_sum (f := fun j => (v j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hh : (penalty n * v i)^2 ≤ 2*penalty n*F.limitBound := by
    have hj := (mul_le_mul_of_nonneg_left hsqi (half_pos hn).le).trans hv
    linarith only [mul_le_mul_of_nonneg_left hj hn.le]
  rw [← he,sub_add_cancel_left,abs_neg]
  exact (sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt hh)

end Sequence
end
end LSV.Calibration.V5
