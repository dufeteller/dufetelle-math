/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Continuation

/-!
# Global finite-rank existence, with the original joint moments at zero
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Direct
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]
  {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d} {ε : ℝ}

namespace Basis
variable (F : Basis P ι) (Z : ScalarRealization A μ) (φ : ι → PlaneTest d)

theorem solve (B : Bounds P D) (hφ : F.test = fun i => (φ i).bounded)
    (hd : Dissipates P A F.L) (hμ : P.Initial μ) (hε : 0 < ε) :
    ∃ m : ℝ → ι → ℝ, Continuous m ∧ m 0 = F.start.initial μ ∧ F.Solves Z φ ε m d.T := by
  let R := ‖F.start.initial μ‖ + F.testNorm + sqrt (2*ε*F.capEnergy μ) + 1
  have hn : 0 ≤ F.testNorm := norm_nonneg _
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨m,hm,h₀,hi,he⟩ := F.clipped_solution Z φ B hε hr.le
  have hstart : ‖m 0‖ < R := by
    rw [h₀]
    unfold R
    linarith [sqrt_nonneg (2*ε*F.capEnergy μ)]
  have restore (b : ℝ) (hb : b ≤ d.T) (h : ∀ t ∈ Icc 0 b, ‖m t‖ ≤ R) :
      F.Solves Z φ ε m b := by
    have hh (t) (ht : t ∈ Icc 0 b) : F.field Z φ ε t (clip R (m t)) =
        F.field Z φ ε t (m t) := by rw [clip_eq (h t ht)]
    refine ⟨(hi.mono_set (Icc_subset_Icc_right hb)).congr_fun hh measurableSet_Icc,fun t ht => ?_⟩
    rw [he t ⟨ht.1,ht.2.trans hb⟩]
    exact congrArg (F.start.initial μ + ·) (setIntegral_congr_fun measurableSet_Ioc
      fun s hs => hh s ⟨hs.1.le,hs.2.trans ht.2⟩)
  refine ⟨m,hm,h₀,restore d.T le_rfl ?_⟩
  intro t ht
  by_contra! h
  let K := Icc 0 t ∩ (fun u => ‖m u‖) ⁻¹' {R}
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hm.norm)
  have heq : K.Nonempty := by
    obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc ht.1 hm.norm.continuousOn
      (show R ∈ Icc ‖m 0‖ ‖m t‖ from ⟨hstart.le,h.le⟩)
    exact ⟨a,ha,ha'⟩
  obtain ⟨b,hb,hmin⟩ := hk.exists_isLeast heq
  have hbe : ‖m b‖ = R := hb.2
  have hb' : b ∈ Ioc 0 d.T := ⟨lt_of_le_of_ne hb.1.1 (by
    intro he'
    rw [← he'] at hbe
    exact hstart.ne hbe),hb.1.2.trans ht.2⟩
  have hs : F.Solves Z φ ε m b := by
    apply restore b hb'.2
    intro r hr'
    by_contra! hbad
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hr'.1 hm.norm.continuousOn
      (show R ∈ Icc ‖m 0‖ ‖m r‖ from ⟨hstart.le,hbad.le⟩)
    have hbs := hmin (show s ∈ K from ⟨⟨hs.1,hs.2.trans (hr'.2.trans hb.1.2)⟩,hs'⟩)
    exact hbad.ne ((congrArg (fun x => ‖m x‖) (le_antisymm (hbs.trans hs.2) hr'.2)).symm.trans
      hbe).symm
  have hu := F.moment_bound Z φ B hφ hd hμ hε hm h₀ hb' hs
  rw [hbe] at hu
  unfold R at hu
  linarith [norm_nonneg (F.start.initial μ)]

end Basis

private theorem moment_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b K : ℝ} (hab : a ≤ b) {F g : ℝ → E} (hK : 0 ≤ K) (hb : ∀ t ∈ Ioc a b, ‖g t‖ ≤ K)
    (hi : IntegrableOn g (Icc a b))
    (he : ∀ t ∈ Icc a b, F t - F a = ∫ s in Ioc a t, g s) :
    AbsolutelyContinuousOnInterval F a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt F (g t) t := by
  have hh : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hi.mono_set Ioc_subset_Icc_self)
  have he' (t : ℝ) (ht : t ∈ Icc a b) : F t = F a + ∫ s in a..t, g s := by
    rw [intervalIntegral.integral_of_le ht.1,← he _ ht]
    abel
  constructor
  · have hl {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
        dist (F t) (F s) ≤ K * dist t s := by
      have h := primitive_increment hi hs ht hst
      rw [← he _ ht,← he _ hs,sub_sub_sub_cancel_right] at h
      rw [dist_eq_norm,h,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)]
      have hh' := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Ioc s t) (f := g) measure_Ioc_lt_top (C := K)
        (fun r hr => hb r ⟨hs.1.trans_lt hr.1,hr.2.trans ht.2⟩)
      rwa [volume_real_Ioc,max_eq_left (sub_nonneg.mpr hst)] at hh'
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨K,hK⟩)
    rw [uIcc_of_le hab]
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rcases le_total y x with h|h
    · exact hl hy hx h
    rw [dist_comm,dist_comm x]
    exact hl hx hy h
  · rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b))]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hh.ae_hasDerivAt_integral]
      with t ht hd
    have hu : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self ht
    apply ((hd hu a left_mem_uIcc).const_add (F a)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact he' _ hs

/-- This scheme has an actual moment path on the closed interval. The
parameter is only evaluated at positive times in the equation. -/
theorem finite_system (B : Bounds P D) (Z : ScalarRealization A μ)
    (hμ : P.Initial μ) (φ : ι → PlaneTest d) {L : ℝ} (hL : 0 < L)
    (hd : Dissipates P A L) (hε : 0 < ε) :
    let F : Basis P ι := ⟨fun i => (φ i).bounded,L,hL⟩
    ∃ m : ℝ → ι → ℝ, Continuous m ∧ m 0 = planeInitial μ φ ∧
      IntegrableOn (fun s => F.field Z φ ε s (m s)) (Icc 0 d.T) ∧
      (∀ t ∈ Icc 0 d.T, m t = planeInitial μ φ +
        ∫ s in Ioc 0 t, F.field Z φ ε s (m s)) ∧
      AbsolutelyContinuousOnInterval m 0 d.T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 d.T), HasDerivAt m (F.field Z φ ε t (m t)) t := by
  intro F
  obtain ⟨m,hm,h₀,hs⟩ := F.solve Z φ B rfl hd hμ hε
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hm.continuousOn (s := Icc 0 d.T))
  obtain ⟨C,hC,h⟩ := F.speed_bound B A Z.Q φ ((R+F.testNorm)/ε)
  refine ⟨m,hm,h₀,hs.1,hs.2,moment_regular d.T_pos.le hC ?_ hs.1 ?_⟩
  · intro t ht
    let W := F.win t ht
    have hw : F.Fits W := ⟨rfl,rfl⟩
    rw [F.field_eq Z φ hw (show t ∈ Icc W.τ d.T from ⟨le_rfl,ht.2⟩)]
    exact h W hw t _ (F.projection_bound hw t _ hε (hR t (Ioc_subset_Icc_self ht)))
  · intro t ht
    exact sub_eq_iff_eq_add'.mpr ((hs.2 t ht).trans (by rw [h₀]))

end
end LSV.Interval.Direct
