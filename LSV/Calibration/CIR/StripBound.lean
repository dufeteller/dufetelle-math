/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.StripCost

/-!
# An integrable majorant for the slice estimates in Section 7.1
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

def localCost (n : ℕ) (z : D.Time × ℝ) :=
  F.inverse n z.1 z.2 + F.fisher n z.1 z.2

theorem localCost_nonneg (n : ℕ) (z : D.Time × ℝ) : 0 ≤ F.localCost n z :=
  add_nonneg (Slice.moment_nonneg _ _) ((F.A n).plainFisher_nonneg F.B _)

theorem localCost_measurable (n : ℕ) : Measurable (F.localCost n) := by
  let A := F.A n
  have hc : Continuous (fun w : Inputs (Fin (n+1)) => (A.slice w).moment (-F.α)) := by
    refine continuous_iff_continuousAt.mpr fun w => (A.variation w).moment ?_
    change 0 < P.ν + -F.α
    linarith [F.shape]
  have hi := (F.input_continuous n).measurable
  exact (hc.measurable.comp hi).add ((A.measurable_X.add
    (A.measurable_I F.B F.polynomial)).comp hi)

def energyOn (n : ℕ) := (F.J n).average (F.localCost n)

theorem energyOn_measurable (n : ℕ) : Measurable (F.energyOn n) :=
  (F.J n).average_measurable F.equation (F.localCost_measurable n)

theorem energyOn_nonneg (n : ℕ) (s : ℝ) : 0 ≤ F.energyOn n s :=
  (F.J n).average_nonneg (F.localCost_nonneg n) s

theorem energyOn_eq (n : ℕ) (t : D.Time) : F.energyOn n t =
    ∫ x, F.localCost n (t,x) ∂(F.Z.Q t : Measure ℝ) := by
  unfold energyOn Scheme.average Scheme.extend
  rw [dite_eq_left (show t.val ∈ Ioc 0 (F.J n).D.T from t.2)]
  rfl

theorem energyOn_bound (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (t : D.Time) (ht : τ ≤ t.val) :
    Integrable (fun x => F.localCost n (t,x)) (F.Z.Q t : Measure ℝ) ∧
    F.energyOn n t ≤ (1+F.K+2*F.spend n t)/F.strength τ := by
  let g x := F.localCost n (t,x)
  let A := F.A n
  let Q := F.Z.Q t
  let u x := A.M (F.input n t x)
  obtain ⟨hl,_,h₃⟩ := F.strength_bounds hτ t ht
  have h (x : ℝ) : g x ≤ (1+u x+2*F.sectionCost n t x)/F.strength τ := by
    have hh := (mul_le_mul_of_nonneg_right h₃
      (A.plainFisher_nonneg F.B (F.input n t x))).trans (F.controls_Fisher n t x)
    rw [le_div_iff₀' hl]
    change F.strength τ*(F.inverse n t x+F.fisher n t x) ≤ 1+u x+2*F.sectionCost n t x
    change F.strength τ*F.fisher n t x ≤ _ at hh
    have hi : F.strength τ*F.inverse n t x ≤ 1+u x+F.sectionCost n t x :=
      F.inverse_control n hτ t ht x
    linarith only [hh,hi]
  have hu := A.mean_cost Q (D.temp F.m t) (F.dual n t)
  have hi : Integrable u (Q : Measure ℝ) := hu.1
  have hj := (integrable_const 1).fun_add hi
  have hh := (F.sectionCost_integrable n t).const_mul 2
  have hk := (hj.fun_add hh).div_const (F.strength τ)
  have mg : Measurable g :=
    (F.localCost_measurable n).comp (measurable_const.prodMk measurable_id)
  have hg : Integrable g (Q : Measure ℝ) := hk.mono' mg.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (F.localCost_nonneg n (t,x))).trans_le (h x))
  have he := integral_mono hg hk h
  rw [integral_div,integral_add hj hh,integral_add (integrable_const _) hi,integral_const,
    probReal_univ,one_smul,integral_const_mul] at he
  rw [F.energyOn_eq,F.spend_eq]
  exact ⟨hg,he.trans (div_le_div_of_nonneg_right
    (add_le_add_left (add_le_add_right (hu.2.2.trans (F.split_bound n t).1) _) _) hl.le)⟩

def stripCap (τ : ℝ) :=
  ((D.T-τ)*(1+F.K)+2*F.K)/F.strength τ

theorem strip_budget (n : ℕ) {τ : ℝ} (hτ : τ ∈ Ioc 0 D.T) :
    IntegrableOn (F.energyOn n) (Icc τ D.T) ∧
    (∫ s in Icc τ D.T, F.energyOn n s) ≤ F.stripCap τ := by
  have hsub : Icc τ D.T ⊆ Ioc 0 D.T := fun _ h => ⟨hτ.1.trans_le h.1,h.2⟩
  have hs : IntegrableOn (F.spend n) (Ioc 0 D.T) := (F.valid n).2.2.2.1
  have hi := (hs.mono_set hsub).const_mul 2
  have hh := ((integrable_const (1+F.K)).fun_add hi).div_const (F.strength τ)
  have he : ∀ᵐ s ∂volume.restrict (Icc τ D.T),
      F.energyOn n s ≤ (1+F.K+2*F.spend n s)/F.strength τ :=
    (ae_restrict_mem measurableSet_Icc).mono fun s ht =>
      (F.energyOn_bound n hτ.1 ⟨s,hsub ht⟩ ht.1).2
  have hj : IntegrableOn (F.energyOn n) (Icc τ D.T) :=
    hh.mono' (F.energyOn_measurable n).aestronglyMeasurable
      (he.mono fun s hx => (Real.norm_of_nonneg (F.energyOn_nonneg n s)).trans_le hx)
  have hk := integral_mono_ae hj hh he
  rw [integral_div,integral_add (integrable_const _) hi,integral_const,
    Measure.real,Measure.restrict_apply_univ,← Measure.real,volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hτ.2),smul_eq_mul,integral_const_mul] at hk
  have hl := (setIntegral_mono_set hs (ae_of_all _ (F.drain_nonneg n (F.u n)))
    (ae_of_all _ hsub)).trans (F.split_bound n D.terminal).2.2
  exact ⟨hj,hk.trans (div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hl two_pos.le) _)
    (F.strength_bounds hτ.1 D.terminal hτ.2).1.le)⟩

end Sequence
end
end LSV.Calibration.CIR
