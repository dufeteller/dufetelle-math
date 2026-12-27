/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Sequence
import LSV.Interval.DissipativeExistence

/-!
# Rank-independent energy, confinement and gradient estimates
-/

/-! ## Confinement from the energy inequality -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {φ : ℕ → PlaneTest d} {L : ℝ}

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)

def confinement (n : ℕ) := d.total (fun z => weightR P z * S.density q n z)

theorem weighted (n : ℕ) :
    Integrable (fun z => weightR P z * S.density q n z) d.cylinder :=
  (S.W n).weighted_integrable q (S.continuous n)

theorem confinement_nonneg (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 d.T) :
    0 ≤ S.confinement q n s := by
  apply integral_nonneg
  intro x
  exact integral_nonneg_of_ae (d.ae_factor.mono fun y hy =>
    mul_nonneg (P.R_pos hs hy).le (S.nonnegative q _ _))

theorem confinement_integral (n : ℕ) :
    (∫ s in Ioc (S.W n).τ d.T, S.confinement q n s) =
      ∫ z, weightR P z * S.density q n z ∂d.cylinder := by
  have hi := S.weighted q n
  have hi' := hi.integral_prod_left
  rw [integral_prod _ hi]
  rw [d.base_eq] at hi' ⊢
  rw [integral_prod _ hi',← setIntegral_congr_set (Ioc_ae_eq_Icc (a := (S.W n).τ) (b := d.T)).symm]
  change (∫ s in Icc (S.W n).τ d.T, S.confinement q n s) = ∫ s in Icc 0 d.T, S.confinement q n s
  have hs : Icc (S.W n).τ d.T ⊆ Icc 0 d.T := Icc_subset_Icc_left (S.W n).hτ.1.le
  rw [← inter_eq_self_of_subset_right hs,← setIntegral_indicator measurableSet_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  by_cases h : s ∈ Icc (S.W n).τ d.T
  · exact indicator_of_mem h _
  · simp [indicator,h,confinement,Model.total,density,Window.joint]

theorem corrected_lower (n : ℕ) (s : ℝ) : 0 ≤ S.energy n s + offset P L := by
  have he := (S.W n).lower (S.θ n) (S.continuous n) s (penalty n) (Q s)
  have hc : 0 ≤ (∫ x, (S.W n).meanCost (S.θ n) s x ∂(Q s : Measure ℝ)) :=
    integral_nonneg fun x => ((S.W n).state (S.θ n) (s,x)).cost_nonneg
  have hl := (S.W n).hL
  have hp := penalty_pos n
  have h := le_trans (by positivity) he
  rw [S.weight n] at h
  exact h

def RateBound (k : ℝ) : Prop :=
  ∀ n, ∀ᵐ s ∂volume.restrict (Icc (S.W n).τ d.T),
    S.energyRate n s + S.confinement q n s ≤ k * (S.energy n s + offset P L)

theorem uniform_budget (he : S.EnergyBalance) {k : ℝ} (hk : 0 ≤ k) (h : S.RateBound q k) :
    ∃ C : ℝ, ∀ n,
      (∀ s ∈ Icc (S.W n).τ d.T, S.energy n s + offset P L ≤ C) ∧
      (∫ z, weightR P z * S.density q n z ∂d.cylinder) ≤ C := by
  let M := L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + 1 + offset P L
  refine ⟨exp (k*d.T)*M,fun n => ?_⟩
  let a := (S.W n).τ
  have ha := (S.W n).hτ
  have hs : Icc a d.T ⊆ Icc 0 d.T := Icc_subset_Icc_left ha.1.le
  have hi : IntegrableOn (S.confinement q n) (Icc a d.T) :=
    (d.total_integrable (S.weighted q n)).mono_set hs
  have hg : ∀ᵐ s ∂volume.restrict (Icc a d.T), 0 ≤ S.confinement q n s :=
    (ae_restrict_mem measurableSet_Icc).mono fun s h' => S.confinement_nonneg q n s (hs h')
  have hc : AbsolutelyContinuousOnInterval (fun s => S.energy n s + offset P L) a d.T := by
    simpa only [AbsolutelyContinuousOnInterval,dist_add_right] using (he n).2.2.1
  have hd := (he n).2.2.2.mono fun s h' => h'.add_const (offset P L)
  have hh := discounted_bound ha.1.le ha.2 hk hc hd (fun t _ => S.corrected_lower n t)
    hi hg (h n)
  have h₀ : S.energy n a + offset P L ≤ M := by
    have hp : penalty n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
    exact add_le_add_left ((S.initial n).trans (add_le_add_right hp _)) _
  have hu := mul_le_mul_of_nonneg_left h₀ (exp_pos (k*d.T)).le
  constructor
  · intro s h'
    have hsub : Ioc a s ⊆ Icc a d.T := fun _ hx => ⟨hx.1.le,hx.2.trans h'.2⟩
    have hpos := integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hg)
    exact (le_add_of_nonneg_right hpos).trans ((hh s h').trans hu)
  · rw [← S.confinement_integral q n]
    exact (le_add_of_nonneg_left (S.corrected_lower n d.T)).trans
      ((hh d.T (right_mem_Icc.mpr ha.2)).trans hu)

theorem limit_of_strong (he : S.EnergyBalance) {k : ℝ} (hk : 0 ≤ k) (h : S.RateBound q k)
    (σ : ℕ → ℕ) (p : Cylinder → ℝ) (hi : Integrable p d.cylinder)
    (hs : Tendsto (fun n => ∫ z, |S.density q (σ n) z - p z| ∂d.cylinder) atTop (𝓝 0)) :
    DensityLimit P (fun n => S.density q (σ n)) p ∧
      ∃ M : ℝ, ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M := by
  obtain ⟨C,hC⟩ := S.uniform_budget q he hk h
  exact ⟨S.density_limit q σ p hi hs ⟨C,fun n => ⟨S.weighted q _,(hC (σ n)).2⟩⟩,
    C - offset P L,fun n t ht => le_sub_iff_add_le.mpr ((hC n).1 t ht)⟩

end PlaneSequence
end
end LSV.Interval

/-! ## Conditional and joint confinement -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {ι : Type*} [Fintype ι]
  {Q : ℝ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {φ : ℕ → PlaneTest d} {L : ℝ}

namespace Window
variable (W : Window P ι)

end Window

theorem PlaneSequence.costR_eq (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) :
    (∫ x, (S.W n).costR (S.θ n) t x ∂(Q t : Measure ℝ)) = S.confinement q n t := by
  rw [← q.law t ((S.W n).live ht),
    integral_withDensity_ofReal _ _ (q.continuous _ ((S.W n).live ht)).measurable.aemeasurable
      (ae_of_all _ fun x => (q.positive _ ((S.W n).live ht) x).le)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he := (S.W n).fibre_average q (S.θ n) ht (fun z => P.R (t,z.2)) x
  exact he.symm.trans (integral_congr_ae (ae_of_all _ fun y =>
    mul_comm (S.density q n ((t,x),y)) (P.R (t,y))))

end
end LSV.Interval

/-! ## The dissipation inequality -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → PlaneTest d} {L : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ}

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)

def gradientDensity (n : ℕ) (z : Cylinder) :=
  z.1.1^2 * (S.density q n z * (S.W n).plane_gradientCost (planePrefix φ n) (S.θ n) z)

theorem gradient_measurable (n : ℕ) : Measurable (S.gradientDensity q n) :=
  ((measurable_fst.comp measurable_fst).pow_const (2 : ℕ)).mul
    ((S.measurable q n).mul ((S.W n).plane_gradientCost_measurable _ (S.continuous n)))

theorem gradient_nonneg (n : ℕ) (z : Cylinder) : 0 ≤ S.gradientDensity q n z :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (S.nonnegative q _ _)
    ((S.W n).plane_gradientCost_nonneg _ _ _))

def gradientMass (n : ℕ) (s : ℝ) :=
  ∫ z, Model.slice (S.gradientDensity q n) s z ∂d.plane

theorem gradientMass_nonneg (n : ℕ) (s : ℝ) : 0 ≤ S.gradientMass q n s :=
  integral_nonneg fun _ => S.gradient_nonneg q _ _

def Dissipative : Prop :=
  ∀ n, ∀ᵐ t ∂volume.restrict (Icc (S.W n).τ d.T),
    Integrable (Model.slice (S.gradientDensity q n) t) d.plane ∧
    S.energyRate n t + S.confinement q n t + d.margin/2 * S.gradientMass q n t ≤
      2*P.C * (S.energy n t + offset P L)

theorem rate_of_dissipation (h : S.Dissipative q) : S.RateBound q (2*P.C) := by
  intro n
  filter_upwards [h n] with t ht
  exact (le_add_of_nonneg_right
    (mul_nonneg (half_pos d.margin_pos).le (S.gradientMass_nonneg q n t))).trans ht.2

theorem mean_cost_bound (n : ℕ) (t : ℝ) :
    (S.W n).L * P.C * (∫ x, (S.W n).meanCost (S.θ n) t x ∂(Q t : Measure ℝ)) ≤
      2*P.C * (S.energy n t + offset P L) := by
  have he := (S.W n).lower (S.θ n) (S.continuous n) t (penalty n) (Q t)
  have hn := mul_nonneg (half_pos (penalty_pos n)).le
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (S.θ n t i))
  have hh := (le_add_of_nonneg_right hn).trans he
  rw [S.weight n] at hh ⊢
  unfold energy
  linarith only [mul_le_mul_of_nonneg_left hh P.C_pos.le]

end PlaneSequence

end
end LSV.Interval

/-! ## Integrated gradient control -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → PlaneTest d} {L : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)

theorem gradientMass_measurable (n : ℕ) : Measurable (S.gradientMass q n) := by
  have hm : Measurable (fun z : Point => S.gradientDensity q n ((z.1,z.2.1),z.2.2)) :=
    (S.gradient_measurable q n).comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := d.plane)).measurable

theorem gradient_off (n : ℕ) {t : ℝ} (ht : t ∉ Icc (S.W n).τ d.T) :
    Model.slice (S.gradientDensity q n) t = 0 := by
  funext z
  simp [Model.slice,gradientDensity,density,Window.joint,ht]

theorem gradient_window (he : S.EnergyBalance) (h : S.Dissipative q) (n : ℕ) :
    IntegrableOn (S.gradientMass q n) (Icc (S.W n).τ d.T) ∧
    d.margin/2 * (∫ t in Ioc (S.W n).τ d.T, S.gradientMass q n t) ≤
      exp (2*P.C*d.T) * (S.energy n (S.W n).τ + offset P L) := by
  let a := (S.W n).τ
  let k := 2*P.C
  let F := fun t => S.energy n t + offset P L
  let g := fun t => d.margin/2 * S.gradientMass q n t
  have ha := (S.W n).hτ
  have hk : 0 ≤ k := mul_nonneg (by norm_num) P.C_pos.le
  have hc : AbsolutelyContinuousOnInterval F a d.T := by
    simpa only [F,AbsolutelyContinuousOnInterval,dist_add_right] using (he n).2.2.1
  have hd := (he n).2.2.2.mono fun t ht => ht.add_const (offset P L)
  have hi : IntegrableOn F (Icc a d.T) := by
    have hh := hc.continuousOn
    rw [uIcc_of_le ha.2] at hh
    exact hh.integrableOn_Icc
  have hp (t : ℝ) : 0 ≤ g t :=
    mul_nonneg (half_pos d.margin_pos).le (S.gradientMass_nonneg q n t)
  have hh : ∀ᵐ t ∂volume.restrict (Icc a d.T), S.energyRate n t + g t ≤ k * F t := by
    filter_upwards [h n,ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact (add_le_add_left (le_add_of_nonneg_right
      (S.confinement_nonneg q n t ⟨ha.1.le.trans ht'.1,ht'.2⟩)) _).trans ht.2
  have hj : IntegrableOn g (Icc a d.T) := by
    refine ((hi.const_mul k).sub (he n).1).mono'
      (measurable_const.mul (S.gradientMass_measurable q n)).aestronglyMeasurable ?_
    filter_upwards [hh] with t ht
    rw [Real.norm_of_nonneg (hp t)]
    exact le_sub_iff_add_le'.mpr ht
  have hu := discounted_bound ha.1.le ha.2 hk hc hd (fun t _ => S.corrected_lower n t)
    hj (ae_of_all _ hp) hh d.T (right_mem_Icc.mpr ha.2)
  have hg := hj.div_const (d.margin/2)
  have hs : (fun t => g t / (d.margin/2)) = S.gradientMass q n := by
    funext t
    exact mul_div_cancel_left₀ _ (half_pos d.margin_pos).ne'
  rw [hs] at hg
  refine ⟨hg,?_⟩
  rw [← integral_const_mul]
  exact (le_add_of_nonneg_left (S.corrected_lower n d.T)).trans hu

theorem gradient_cylinder (he : S.EnergyBalance) (h : S.Dissipative q) (n : ℕ) :
    Integrable (S.gradientDensity q n) d.cylinder ∧
    (∫ z, S.gradientDensity q n z ∂d.cylinder) =
      ∫ t in Ioc (S.W n).τ d.T, S.gradientMass q n t := by
  let a := (S.W n).τ
  let J := (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm
  have hm : MeasurePreserving J (d.clock.prod d.plane) d.cylinder := by
    unfold Model.cylinder
    rw [d.base_eq]
    exact (measurePreserving_prodAssoc d.clock (volume : Measure ℝ) d.factor).symm _
  have hs : Icc a d.T ⊆ Icc 0 d.T := Icc_subset_Icc_left (S.W n).hτ.1.le
  have hj : Function.support (S.gradientMass q n) ⊆ Icc a d.T := by
    apply Function.support_subset_iff'.mpr
    intro t ht
    rw [gradientMass,S.gradient_off q n ht]
    exact integral_zero _ _
  have hi : Integrable (S.gradientMass q n) d.clock := by
    rw [← integrableOn_iff_integrable_of_support_subset hj,IntegrableOn,Model.clock,
      Measure.restrict_restrict_of_subset hs]
    exact (S.gradient_window q he h n).1
  have hh : Integrable (S.gradientDensity q n ∘ J) (d.clock.prod d.plane) := by
    apply (integrable_prod_iff ((S.gradient_measurable q n).comp hm.measurable).aestronglyMeasurable).mpr
    constructor
    · have ha := (ae_restrict_iff' measurableSet_Icc).mp (h n)
      filter_upwards [ae_restrict_of_ae ha] with t ht
      change Integrable (Model.slice (S.gradientDensity q n) t) d.plane
      by_cases ht' : t ∈ Icc a d.T
      · exact (ht ht').1
      rw [S.gradient_off q n ht']
      exact integrable_zero _ _ _
    · refine hi.congr (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun z => ?_))
      exact (Real.norm_of_nonneg (S.gradient_nonneg q n (J (t,z)))).symm
  refine ⟨(hm.integrable_comp_emb J.measurableEmbedding).mp hh,?_⟩
  rw [← hm.integral_comp J.measurableEmbedding]
  refine (integral_prod _ hh).trans ?_
  change (∫ t, S.gradientMass q n t ∂d.clock) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (Function.support_subset_iff'.mp hj),
    Model.clock,Measure.restrict_restrict_of_subset hs,
    setIntegral_congr_set (Ioc_ae_eq_Icc (a := a) (b := d.T))]

theorem uniform_gradients (he : S.EnergyBalance) (h : S.Dissipative q) :
    ∃ C : ℝ, ∀ n, Integrable (S.gradientDensity q n) d.cylinder ∧
      (∫ z, S.gradientDensity q n z ∂d.cylinder) ≤ C := by
  obtain ⟨C,hC⟩ := S.uniform_budget q he (mul_nonneg (by norm_num) P.C_pos.le)
    (S.rate_of_dissipation q h)
  refine ⟨exp (2*P.C*d.T)*C / (d.margin/2),fun n => ?_⟩
  obtain ⟨hi,hh⟩ := S.gradient_cylinder q he h n
  refine ⟨hi,?_⟩
  rw [hh,le_div_iff₀' (half_pos d.margin_pos)]
  exact (S.gradient_window q he h n).2.trans (mul_le_mul_of_nonneg_left
    ((hC n).1 _ (left_mem_Icc.mpr (S.W n).hτ.2)) (exp_pos _).le)

end PlaneSequence
end
end LSV.Interval

/-! ## A joint bound independent of rank -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → PlaneTest d} {L : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ}

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)

structure Estimates (C : ℝ) : Prop where
  positive : 0 < C
  energy : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t + offset P L ≤ C
  confinement : ∀ n, (∫ z, weightR P z * S.density q n z ∂d.cylinder) ≤ C
  integrable : ∀ n, Integrable (S.gradientDensity q n) d.cylinder
  gradients : ∀ n, (∫ z, S.gradientDensity q n z ∂d.cylinder) ≤ C

theorem estimates (he : S.EnergyBalance) (h : S.Dissipative q) :
    ∃ C : ℝ, S.Estimates q C := by
  obtain ⟨C,hC⟩ := S.uniform_budget q he (mul_nonneg (by norm_num) P.C_pos.le)
    (S.rate_of_dissipation q h)
  obtain ⟨K,hK⟩ := S.uniform_gradients q he h
  have hc : C ≤ max 1 (max C K) := (le_max_left _ _).trans (le_max_right _ _)
  have hk : K ≤ max 1 (max C K) := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨_,zero_lt_one.trans_le (le_max_left _ _),fun n t ht => ((hC n).1 t ht).trans hc,
    fun n => (hC n).2.trans hc,fun n => (hK n).1,fun n => (hK n).2.trans hk⟩

end PlaneSequence

end
end LSV.Interval
