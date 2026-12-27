/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.InitialBudget
import LSV.Calibration.V5.LocalExistence

/-!
# Global continuation of the V5 moment dynamics

The cutoff used for existence stays inactive by a first hitting time
argument. The bounds on U, R, the penalization and the weighted squares
come from a single rank-independent estimate.
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {ε : ℝ} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {A : Stage P ι}

namespace Stage.Projection
variable (J : Projection A Z ε) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (h : Dissipates Y H A.L) (hε : 0 < ε) (eq : PriceEquation d.a d.T Z.Q)
  (hμ : P.Initial μ) {m : ℝ → ι → ℝ} (hm : Continuous m) (h₀ : m 0 = A.initial μ)

include h hε hφ eq hm h₀ hμ in
theorem moment_bound {b : ℝ} (hb : b ∈ Ioc 0 d.T) (hs : J.Solves φ m b) :
    ‖m b‖ ≤ ‖fun i => ‖A.test i‖‖ + sqrt (2*ε*Y.cap H A.L μ) := by
  let t : Ioc (0:ℝ) d.T := ⟨b,hb⟩
  let v := J.θ (t,m b)
  have he := (J.initial_budget φ hφ h hε eq hμ hm h₀ hb hs).2
  have hp := (A.atTime t).budget_nonneg (Z.Q b) v (f := P.U)
    (fun y hy => zero_le_one.trans (P.lower _ (Ioc_subset_Icc_self hb) _ hy))
  have hg := integral_nonneg (f := J.spent φ m) (μ := volume.restrict (Ioc 0 b)) (J.spent_nonneg φ m)
  have hv : ε/2 * ∑ i, (v i)^2 ≤ Y.cap H A.L μ :=
    ((le_add_of_nonneg_left (mul_nonneg (half_pos A.positive).le hp)).trans
      (le_add_of_nonneg_right hg)).trans he
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hsqi : (v i)^2 ≤ ∑ j, (v j)^2 :=
    Finset.single_le_sum (f := fun j => (v j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hh : (ε * v i)^2 ≤ 2*ε*Y.cap H A.L μ := by
    have hj := (mul_le_mul_of_nonneg_left hsqi (half_pos hε).le).trans hv
    linarith only [mul_le_mul_of_nonneg_left hj hε.le]
  have hid : ((A.atTime t).problem (Z.Q b)).raw v i + ε * v i = m b i :=
    congrFun (J.corrected (t,m b)) i
  rw [← hid]
  exact (norm_add_le _ _).trans (add_le_add
    (((A.atTime t).raw_bound (Z.Q b) v i).trans ((le_abs_self _).trans
      (norm_le_pi_norm (fun j => ‖A.test j‖) i)))
    ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt hh)))

include h hε hφ eq hμ in
theorem global_solution :
    ∃ m : ℝ → ι → ℝ, Continuous m ∧ m 0 = A.initial μ ∧ J.Solves φ m d.T := by
  let R := ‖A.initial μ‖ + ‖fun i => ‖A.test i‖‖ + sqrt (2*ε*Y.cap H A.L μ) + 1
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨m,hm,h₀,restore⟩ := J.clipped φ h.large hε B H hr.le
  have hstart : ‖m 0‖ < R := by
    rw [h₀]
    unfold R
    linarith [sqrt_nonneg (2*ε*Y.cap H A.L μ),norm_nonneg (fun i => ‖A.test i‖)]
  refine ⟨m,hm,h₀,restore d.T ⟨d.T_pos.le,le_rfl⟩ ?_⟩
  intro t ht
  by_contra! htoo
  let K := Icc 0 t ∩ (fun u => ‖m u‖) ⁻¹' {R}
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hm.norm)
  have heq : K.Nonempty := by
    obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc ht.1 hm.norm.continuousOn
      (show R ∈ Icc ‖m 0‖ ‖m t‖ from ⟨hstart.le,htoo.le⟩)
    exact ⟨a,ha,ha'⟩
  obtain ⟨b,hb,hmin⟩ := hk.exists_isLeast heq
  have hbe : ‖m b‖ = R := hb.2
  have hb' : b ∈ Ioc 0 d.T := ⟨lt_of_le_of_ne hb.1.1 (by
    intro he'
    rw [← he'] at hbe
    exact hstart.ne hbe),hb.1.2.trans ht.2⟩
  have hs : J.Solves φ m b := by
    apply restore b ⟨hb'.1.le,hb'.2⟩
    intro r hr'
    by_contra! hbad
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hr'.1 hm.norm.continuousOn
      (show R ∈ Icc ‖m 0‖ ‖m r‖ from ⟨hstart.le,hbad.le⟩)
    have hbs := hmin (show s ∈ K from ⟨⟨hs.1,hs.2.trans (hr'.2.trans hb.1.2)⟩,hs'⟩)
    exact hbad.ne ((congrArg (fun x => ‖m x‖) (le_antisymm (hbs.trans hs.2) hr'.2)).symm.trans
      hbe).symm
  have hu := J.moment_bound φ hφ h hε eq hμ hm h₀ hb' hs
  rw [hbe] at hu
  unfold R at hu
  linarith [norm_nonneg (A.initial μ)]

end Stage.Projection
/-- The parameter threshold and the right hand side precede the choice
of any finite system. At every end date one bound controls all four
positive terms in (47) and the coercivity estimate. -/
theorem finite_rank_global {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
    (H : Target d) (B : Bounds P D) (hμ : P.Initial μ) (Z : Coupling d μ Ω)
    (eq : PriceEquation d.a d.T Z.Q) (Y : ScoreData B Z.Q) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∃ hL : (P.rate + 4*P.alpha)*d.T^2 ≤ L,
    ∀ (ι : Type) [Fintype ι] (φ : ι → smoothCompactTests) (ε : ℝ), 0 < ε →
      let A := finiteStage P φ L hL
      ∃ (J : A.Projection Z ε) (m : ℝ → ι → ℝ),
        Continuous m ∧ m 0 = A.initial μ ∧ J.Solves φ m d.T ∧
        ∀ t : Ioc (0:ℝ) d.T, let v := J.θ (t,m t)
        IntegrableOn (J.spent φ m) (Ioc 0 t.val) ∧
        L/2 * (A.atTime t).budget v (Z.Q t) P.U + ε/2 * ∑ i, (v i)^2 +
          (∫ s in Ioc 0 t.val, J.spent φ m s) ≤ Y.cap H L μ := by
  obtain ⟨K,hK,k⟩ := Y.dissipates H
  refine ⟨K,hK,fun L hl => ⟨(k L hl).large,?_⟩⟩
  intro κ inst ψ ε hε F
  obtain ⟨J⟩ := F.projection Z (k L hl).large hε
  obtain ⟨m,hm,h₀,hs⟩ := J.global_solution ψ rfl (k L hl) hε eq hμ
  refine ⟨J,m,hm,h₀,hs,fun t => ?_⟩
  exact J.initial_budget ψ rfl (k L hl) hε eq hμ hm h₀ t.property
    ⟨hs.1.mono_set (Icc_subset_Icc_right t.property.2),
      fun s hu => hs.2 _ (Icc_subset_Icc_right t.property.2 hu)⟩

end
end LSV.Calibration.V5
