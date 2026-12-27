/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.WeakRate
import LSV.Interval.MomentControl

/-!
# Identification of the interior equations on the selected tests

The finite density vanishes before its starting time. Its zero extension
contributes no generator integral there. For each fixed test, the
uniform error in the actual moments vanishes, and the time primitives
converge uniformly. No pointwise convergence of conditional means or
extra assumption about convergence at specified time slices is made.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {φ : ℕ → InteriorTest d} {L : ℝ} {pn : ℕ → Cylinder → ℝ} {p : Cylinder → ℝ}

def InteriorTest.slice (f : InteriorTest d) (p : Cylinder → ℝ) (t : ℝ) :=
  ∫ z, Model.slice p t z * f.φ z ∂d.plane

def InteriorTest.rhs (f : InteriorTest d) (B : Bounds P D) (A : Target d)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (p : Cylinder → ℝ) (t : ℝ) :=
  (∫ z, f.φ z ∂(μ : Measure (ℝ × ℝ))) + ∫ s in Ioc 0 t, f.rate B A p s

theorem Strong.slices (H : Strong d.cylinder pn p) (f : InteriorTest d) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ᵐ t ∂d.clock, Tendsto (fun n => f.slice (pn (r n)) t) atTop (𝓝 (f.slice p t)) := by
  let k := fun z : Cylinder => f.φ (z.1.2,z.2)
  have hk : Measurable k := f.φ.property.1.continuous.measurable.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hs := H.bounded k hk (K := ‖f.bounded‖)
    (ae_of_all _ fun z => f.bounded.norm_coe_le_norm (z.1.2,z.2))
  let J := (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm
  have hm : MeasurePreserving J (d.clock.prod d.plane) d.cylinder := by
    unfold Model.cylinder
    rw [d.base_eq]
    exact (measurePreserving_prodAssoc d.clock (volume : Measure ℝ) d.factor).symm _
  let G (u : Cylinder → ℝ) (z : Point) := k (J z) * u (J z)
  have hlim : Tendsto (fun n => ∫ z, |G (pn n) z - G p z| ∂d.clock.prod d.plane)
      atTop (𝓝 0) := by
    refine hs.2.2.congr' (Eventually.of_forall fun n => ?_)
    exact (hm.integral_comp J.measurableEmbedding
      (fun z => |k z * pn n z - k z * p z|)).symm
  obtain ⟨r,hr,h⟩ := LSV.weighted_marginal_ae_subsequence (fun n => G (pn n)) (G p)
    (fun n => hm.integrable_comp_of_integrable (hs.2.1 n)) (hm.integrable_comp_of_integrable hs.1)
    hlim
  have he (u : Cylinder → ℝ) (t : ℝ) : (∫ z, G u (t,z) ∂d.plane) = f.slice u t :=
    integral_congr_ae (ae_of_all _ fun z => mul_comm (f.φ z) (Model.slice u t z))
  simp_rw [he] at h
  exact ⟨r,hr,h⟩

namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)
  (B : Bounds P D) (A : Target d)

theorem prediction_eq (n : ℕ) (i : Fin (n+1)) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T)
    (hi : IntegrableOn ((φ i.val).rate B A (S.density q n)) (Icc 0 d.T)) :
    S.predicted n i t = (φ i.val).rhs B A μ (S.density q n) t := by
  let g := (φ i.val).rate B A (S.density q n)
  have hz : (∫ s in Ioc 0 (S.W n).τ, g s) = 0 := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    exact (S.W n).off_rate q (S.θ n) (fun h => hs.2.not_ge h.1) B A _
  have h₀ : (S.W n).τ ∈ Icc 0 d.T := ⟨(S.W n).hτ.1.le,(S.W n).hτ.2⟩
  have he := primitive_increment hi h₀ ⟨h₀.1.trans ht.1,ht.2⟩ ht.1
  rw [hz,sub_zero] at he
  unfold predicted InteriorTest.rhs
  rw [he]
  refine congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_)
  exact ((S.W n).rate_eq_rhs q (S.θ n) (show s ∈ Icc (S.W n).τ d.T from
    ⟨hs.1.le,hs.2.trans ht.2⟩) B A (prefixTests φ n) i).symm

variable {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
  (H : DensityLimit P (fun n => S.density q (σ n)) p)
  {M : ℝ} (hM : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M)

include hσ H hM in
theorem test_limit (k : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 d.T) :
    Tendsto (fun n => (φ k).slice (S.density q (σ n)) t) atTop
      (𝓝 ((φ k).rhs B A μ p t)) := by
  have hr := H.rates B A (φ k)
  have hl : Tendsto (fun n => (φ k).rhs B A μ (S.density q (σ n)) t)
      atTop (𝓝 ((φ k).rhs B A μ p t)) :=
    tendsto_const_nhds.add (hr.2.2.tendsto_at ⟨ht.1.le,ht.2⟩)
  have he : Tendsto (fun n => (φ k).slice (S.density q (σ n)) t -
      (φ k).rhs B A μ (S.density q (σ n)) t) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hσ.eventually (eventually_ge_atTop k),
      (S.starts.comp hσ).eventually (gt_mem_nhds ht.1),
      hσ.eventually (S.balance_error q hM ε hε)] with n hn hn' h
    let i : Fin (σ n + 1) := ⟨k,Nat.lt_succ_of_le hn⟩
    have hw : t ∈ Icc (S.W (σ n)).τ d.T := ⟨hn'.le,ht.2⟩
    have he := h i t hw
    rw [S.prediction_eq q B A _ i hw (hr.2.1 n)] at he
    rw [Real.dist_eq,sub_zero]
    exact he
  simpa only [sub_add_cancel,zero_add] using he.add hl

include hσ H hM in
theorem slice_balance :
    ∀ᵐ t ∂d.clock, ∀ k : ℕ, (φ k).slice p t = (φ k).rhs B A μ p t := by
  apply ae_all_iff.mpr
  intro k
  obtain ⟨r,hr,ha⟩ := H.strong.slices (φ k)
  filter_upwards [ha,d.ae_clock] with t hl ht
  exact tendsto_nhds_unique hl ((S.test_limit q B A hσ H hM k t ht).comp hr.tendsto_atTop)

include hσ H hM in
/-- No convergence at either endpoint is postulated. Both the initial
trace and the terminal test identity follow from continuity of the
candidate curve and the interior a.e. time identity. -/
theorem curve_balance (hp : Measurable p) (C : ℝ → ProbabilityMeasure (ℝ × ℝ))
    (hc : ContinuousOn C (Icc 0 d.T))
    (hlaw : ∀ᵐ t ∂d.clock, (C t : Measure (ℝ × ℝ)) = d.sliceLaw p t) :
    ∀ t ∈ Icc 0 d.T, ∀ k : ℕ,
      (∫ z, (φ k).φ z ∂(C t : Measure (ℝ × ℝ))) = (φ k).rhs B A μ p t := by
  intro t ht k
  have ha := S.slice_balance q B A hσ H hM
  have he : (fun s => ∫ z, (φ k).bounded z ∂(C s : Measure (ℝ × ℝ))) =ᵐ[d.clock]
      (φ k).rhs B A μ p := by
    have hh := H.limit_nonnegative
    unfold Model.cylinder at hh
    rw [d.base_eq] at hh
    have hm := (measurePreserving_prodAssoc d.clock (volume : Measure ℝ) d.factor).symm
      MeasurableEquiv.prodAssoc
    have hn : ∀ᵐ s ∂d.clock, ∀ᵐ z ∂d.plane, 0 ≤ Model.slice p s z :=
      Measure.ae_ae_of_ae_prod (hm.quasiMeasurePreserving.ae hh)
    filter_upwards [hlaw,ha,hn] with s h₁ h₂ h₃
    have hmp : Measurable (Model.slice p s) :=
      hp.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    rw [h₁,Model.sliceLaw,integral_withDensity_ofReal _ _ hmp.aemeasurable h₃]
    exact h₂ k
  have hl := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (φ k).bounded).comp_continuousOn hc
  have hr : ContinuousOn ((φ k).rhs B A μ p) (Icc 0 d.T) := by
    have hi := (H.rates B A (φ k)).1
    rw [← uIcc_of_le d.T_pos.le] at hi
    have hh := intervalIntegral.continuousOn_primitive_interval hi
    rw [uIcc_of_le d.T_pos.le] at hh
    unfold InteriorTest.rhs
    apply continuousOn_const.add
    exact hh.congr fun s hs => (intervalIntegral.integral_of_le hs.1).symm
  exact Measure.eqOn_Icc_of_ae_eq volume d.T_pos.ne he hl hr ht

end Approximation
end
end LSV.Interval
