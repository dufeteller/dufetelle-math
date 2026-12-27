/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Sequence
import LSV.Calibration.V5.ActionBound

/-!
# A uniform time modulus for ambient test moments, including the initial date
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

namespace Sequence
variable (F : Sequence H Y φ)

def velocity (n : ℕ) (i : Fin (n+1)) (s : ℝ) :=
  (F.J n).rate (tests φ n) s (F.m n s) i

theorem velocity_integrable (n : ℕ) (i : Fin (n+1)) :
    IntegrableOn (F.velocity n i) (Icc 0 d.T) :=
  (ContinuousLinearMap.proj i : (Fin (n+1) → ℝ) →L[ℝ] ℝ).integrable_comp (F.solves n).1

theorem increment (n : ℕ) (i : Fin (n+1)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d.T) :
    F.m n t i - F.m n s i = ∫ r in Ioc s t, F.velocity n i r := by
  have ha : s ∈ Icc 0 d.T := ⟨hs,hst.trans ht⟩
  have hb : t ∈ Icc 0 d.T := ⟨hs.trans hst,ht⟩
  have hi := (F.solves n).1.mono_set (show Ioc s t ⊆ Icc 0 d.T from
    fun _ hx => ⟨hs.trans hx.1.le,hx.2.trans ht⟩)
  have he := (ContinuousLinearMap.proj i : (Fin (n+1) → ℝ) →L[ℝ] ℝ).integral_comp_comm hi
  rw [← Pi.sub_apply,(F.solves n).2 t hb,(F.solves n).2 s ha,add_sub_add_left_eq_sub,
    Interval.primitive_increment (F.solves n).1 ha hb hst]
  exact he.symm

theorem velocity_control (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (i : Fin (n+1)), i.val = j →
      ∀ s ∈ Ioc 0 d.T, |F.velocity n i s| ≤ K + δ * F.spend n s := by
  obtain ⟨K,hK,k⟩ := B.generator_bound H (φ j) hδ
  refine ⟨K,hK,fun n i hij s hs => ?_⟩
  let t : Ioc (0:ℝ) d.T := ⟨s,hs⟩
  let A := (F.A n).atTime t
  let v := (F.J n).θ (t,F.m n s)
  let ν := (Z.Q s : Measure ℝ)
  have hr := (A.regular_mean (F.scale n) P.growth.1).integrable t v ν
  have hg := (A.generator_regular (F.scale n) B H (φ j)).integrable t v ν
  have hc : Integrable (fun _ : ℝ => K) ν := integrable_const _
  have hb := integral_mono hg.abs (hc.fun_add (hr.const_mul δ))
    (fun x => k A (F.scale n) (A.input v x))
  rw [integral_add hc (hr.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul] at hb
  have hd : 0 ≤ A.totalDissipation (tests φ n) v (Z.Q s) :=
    integral_nonneg fun _ => A.dissipation_nonneg _ _
  unfold velocity Stage.Projection.rate Stage.Projection.field spend Stage.Projection.spent
  rw [dite_eq_left hs,dite_eq_left hs,tests,hij]
  exact abs_integral_le_integral_abs.trans (hb.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (by positivity : 0 ≤ s^2/8) hd)) hδ.le) _))

theorem moment_modulus (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ d.T →
      dist (Tests.value (φ j) (F.law n t)) (Tests.value (φ j) (F.law n s)) ≤ K*(t-s) + ε := by
  let δ := (ε/2)/(|F.limitBound|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hh : δ*F.limitBound ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one)) hδ.le).trans ?_
    exact (div_mul_cancel₀ _ (by positivity : |F.limitBound|+1 ≠ 0)).le
  obtain ⟨K,hK,k⟩ := F.velocity_control j hδ
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop j,F.error_tends.eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))] with n hn he
  intro s t hs hst ht
  let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hn⟩
  have hu : Ioc s t ⊆ Ioc (0:ℝ) d.T := Ioc_subset_Ioc hs ht
  obtain ⟨hi,hb⟩ := F.total_spend n
  have he' : (∫ r in Ioc s t, F.spend n r) ≤ F.limitBound :=
    (setIntegral_mono_set hi (ae_of_all _ ((F.J n).spent_nonneg (tests φ n) (F.m n)))
      (ae_of_all _ hu)).trans hb
  have hv := (F.velocity_integrable n i).mono_set (hu.trans Ioc_subset_Icc_self)
  have hc : IntegrableOn (fun _ : ℝ => K) (Ioc s t) := integrable_const _
  have hx : |F.m n t i - F.m n s i| ≤ K*(t-s) + ε/2 := by
    rw [F.increment n i hs hst ht]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae hv.abs
      (Integrable.fun_add hc ((hi.mono_set hu).const_mul δ))
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => k n i rfl r (hu hr))).trans ?_)
    rw [integral_add hc ((hi.mono_set hu).const_mul _),integral_const_mul,integral_const,
      Measure.real,Measure.restrict_apply_univ,← Measure.real,volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr hst),smul_eq_mul,mul_comm _ K]
    exact add_le_add_right ((mul_le_mul_of_nonneg_left he' hδ.le).trans hh) _
  have h₁ := F.balance n i (show s ∈ Icc 0 d.T from ⟨hs,hst.trans ht⟩)
  have h₂ := F.balance n i (show t ∈ Icc 0 d.T from ⟨hs.trans hst,ht⟩)
  change |Tests.value (φ j) (F.law n s) - F.m n s i| ≤ _ at h₁
  change |Tests.value (φ j) (F.law n t) - F.m n t i| ≤ _ at h₂
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [he,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp hx).1,(abs_le.mp hx).2]

end Sequence
end
end LSV.Calibration.V5
