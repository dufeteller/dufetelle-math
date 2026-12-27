/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Control
import LSV.Calibration.V5.Field
import LSV.Calibration.V5.ScalarPath
import LSV.Interval.Envelope

/-!
# Pairing with a time-dependent price law under (H)
-/

open MeasureTheory Set Real Filter
open scoped Topology
open LSV.Interval (Parameter)
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


open LSV.Interval (Controlled NearDiagonal primitive_increment)
open scoped ContDiff

theorem Target.abs_le (H : Target d) (t : ℝ) (ht : t ∈ Icc 0 d.T) (x : ℝ) :
    |d.a (t,x)| ≤ H.amax := by
  rw [abs_of_pos (H.amin_pos.trans_le (H.bounds _ ht _).1)]
  exact (H.bounds _ ht x).2

def Data.priceAverage (d : Data) (Q : ℝ → ProbabilityMeasure ℝ)
    (g : ℝ → ℝ) (s : ℝ) :=
  ∫ x, d.a (s,x)/2 * g x ∂(Q s : Measure ℝ)

theorem Target.priceAverage_bound (H : Target d) (Q : ℝ → ProbabilityMeasure ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 d.T) {g : ℝ → ℝ} {M : ℝ} (hb : ∀ x, ‖g x‖ ≤ M) :
    ‖d.priceAverage Q g s‖ ≤ H.amax / 2 * M := by
  have hh (x : ℝ) : ‖d.a (s,x)/2 * g x‖ ≤ H.amax / 2 * M := by
    rw [norm_mul,norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul (div_le_div_of_nonneg_right (H.abs_le _ hs x) (by norm_num))
      (hb x) (norm_nonneg _) (half_pos (H.amax_pos)).le
  have h := norm_integral_le_of_norm_le_const (μ := (Q s : Measure ℝ)) (ae_of_all _ hh)
  simpa only [Data.priceAverage,probReal_univ,mul_one] using h

theorem Target.priceAverage_integrable (H : Target d) {Q : ℝ → ProbabilityMeasure ℝ}
    (hc : Continuous Q) {g : ℝ × ℝ → ℝ} (hm : Measurable g)
    {a : ℝ} (ha : 0 ≤ a) {M : ℝ} (hb : ∀ s ∈ Icc a d.T, ∀ x, ‖g (s,x)‖ ≤ M) :
    IntegrableOn (fun s => d.priceAverage Q (fun x => g (s,x)) s) (Icc a d.T) := by
  have hm' := scalar_narrow_pairing_measurable Q hc (fun z => d.a z/2*g z)
    ((d.ma.div_const 2).mul hm)
  refine Integrable.of_bound hm'.aestronglyMeasurable (H.amax / 2 * M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact H.priceAverage_bound Q ⟨ha.trans hs.1,hs.2⟩ (hb s hs)

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (v : ι → ℝ)
def difference (x : ℝ) :=
  deriv (deriv (A.deviation v)) x - deriv (A.deviation v) x

include hφ in
theorem spatial_formula (x : ℝ) : A.difference v x =
    A.scale * (A.secondMean φ v x - (A.firstMean φ v x)^2) - A.scale * A.firstMean φ v x := by
  rw [difference,A.spatial_dxx φ hφ,A.spatial_dx φ hφ]

include hφ in
theorem spatial_regular :
    Continuous (A.difference v) ∧ HasCompactSupport (A.difference v) := by
  obtain ⟨hs,hk⟩ := A.spatial_test φ hφ v
  have h₁ := (contDiff_infty_iff_deriv.mp hs).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  exact ⟨h₂.continuous.sub h₁.continuous,hk.deriv.deriv.sub hk.deriv⟩

include hφ in
theorem scalar_increment (H : Target d) {Q : ℝ → ProbabilityMeasure ℝ}
    (hq : PriceEquation d.a d.T Q) :
    IntegrableOn (d.priceAverage Q (A.difference v)) (Icc 0 d.T) ∧
    ∀ s ∈ Icc 0 d.T, ∀ t ∈ Icc 0 d.T, s ≤ t →
      (∫ x, A.psi v x ∂(Q t : Measure ℝ)) - (∫ x, A.psi v x ∂(Q s : Measure ℝ)) =
        ∫ r in Ioc s t, d.priceAverage Q (A.difference v) r := by
  obtain ⟨hc,heq⟩ := hq
  obtain ⟨hs,hk⟩ := A.spatial_test φ hφ v
  obtain ⟨hsc,hsk⟩ := A.spatial_regular φ hφ v
  obtain ⟨C,hC⟩ := hsk.exists_bound_of_continuous hsc
  have hi : IntegrableOn (d.priceAverage Q (A.difference v)) (Icc 0 d.T) :=
    H.priceAverage_integrable hc (g := fun w => A.difference v w.2)
      (hsc.measurable.comp measurable_snd) le_rfl (fun _ _ => hC)
  have hh (s : ℝ) (hs' : s ∈ Icc 0 d.T) :
      (∫ x, A.psi v x ∂(Q s : Measure ℝ)) - A.psi 0 0 =
      (∫ x, A.deviation v x ∂(Q 0 : Measure ℝ)) +
        ∫ r in Ioc 0 s, d.priceAverage Q (A.difference v) r := by
    have he := heq (A.deviation v) hs hk s hs'
    rw [intervalIntegral.integral_of_le hs'.1] at he
    refine Eq.trans ?_ he
    unfold deviation
    rw [integral_sub (A.integrable_psi v (Q s : Measure ℝ)) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  refine ⟨hi,fun s hs' t ht hst => ?_⟩
  rw [← primitive_increment hi hs' ht hst]
  linarith [hh s hs',hh t ht]

end Stage

variable {F : Parameter ι → ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype ι] in
theorem Coupling.path_average (Z : Coupling d μ Ω) (H : Controlled F)
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {τ σ : X → ℝ} (ht : Continuous τ) (hs : Continuous σ) {v : X → ι → ℝ} (hv : Continuous v) :
    Continuous (fun w => ∫ x, F (τ w,v w,x) ∂(Z.Q (σ w) : Measure ℝ)) := by
  have he (w : X) : (∫ x, F (τ w,v w,x) ∂(Z.Q (σ w) : Measure ℝ)) =
      ∫ o, F (τ w,v w,Z.X (σ w) o) ∂(Z.ν : Measure Ω) := by
    have hm : Continuous (fun x => F (τ w,v w,x)) := H.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    rw [← Z.price,integral_map (Z.measurable _).aemeasurable hm.aestronglyMeasurable]
  simp_rw [he]
  apply continuous_iff_continuousAt.mpr
  intro w
  obtain ⟨C,h⟩ := H.bound (isCompact_closedBall w 1) ht hv
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun u => ((H.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable.comp
        (Z.measurable _)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds w zero_lt_one] with u hu
    exact ae_of_all _ fun _ => h _ hu _
  · exact ae_of_all _ fun z => (H.continuous.comp (ht.prodMk
      (hv.prodMk ((Z.continuous z).comp hs)))).continuousAt

variable (A : Target d) (Q : ℝ → ProbabilityMeasure ℝ)

omit [Fintype ι] in
include A in
theorem weighted_integrable (H : Controlled F)
    {a : ℝ} (ha : 0 ≤ a) (hq : Continuous Q)
    {τ : ℝ → ℝ} (ht : Continuous τ) {v : ℝ → ι → ℝ} (hv : Continuous v) :
    IntegrableOn (fun s => d.priceAverage Q (fun x => F (τ s,v s,x)) s) (Icc a d.T) := by
  obtain ⟨C,h⟩ := H.bound (isCompact_Icc (a := a) (b := d.T)) ht hv
  exact A.priceAverage_integrable hq (g := fun w => F (τ w.1,v w.1,w.2))
    (H.continuous.comp ((ht.comp continuous_fst).prodMk
      ((hv.comp continuous_fst).prodMk continuous_snd))).measurable ha h

omit [Fintype ι] in
include A in
theorem weighted_diagonal (H : Controlled F)
    {a : ℝ} (ha : 0 ≤ a)
    {τ : ℝ × ℝ → ℝ} (ht : Continuous τ) {v : ℝ × ℝ → ι → ℝ} (hv : Continuous v) :
    NearDiagonal (fun s u => d.priceAverage Q (fun x => F (τ (s,u),v (s,u),x)) s) a d.T := by
  intro ε hε
  have hA := A.amax_pos
  have hk : IsCompact (Icc a d.T ×ˢ Icc a d.T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hδ,hu⟩ := H.modulus hk ht hv (ε / (A.amax/2)) (by positivity)
  refine ⟨δ,hδ,fun s hs u hw hd => ?_⟩
  have htime : s ∈ Icc 0 d.T := ⟨ha.trans hs.1,hs.2⟩
  have hdiff := hu (s,u) ⟨hs,hw⟩ (s,s) ⟨hs,hs⟩ (by simp [Prod.dist_eq,hd])
  have hb : ∀ᵐ x ∂(Q s : Measure ℝ), ‖d.a (s,x)/2‖ ≤ A.amax/2 := by
    refine ae_of_all _ fun x => ?_
    rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (A.abs_le s htime x) (by norm_num)
  have hi (r : ℝ) : Integrable
      (fun x => d.a (s,x)/2 * F (τ (s,r),v (s,r),x)) (Q s : Measure ℝ) :=
    (H.integrable _ _ _).bdd_mul
      ((d.ma.comp (measurable_const.prodMk measurable_id)).div_const _).aestronglyMeasurable hb
  have hh := A.priceAverage_bound Q htime (g := fun x => F (τ (s,u),v (s,u),x) -
    F (τ (s,s),v (s,s),x)) hdiff
  rw [mul_div_cancel₀ _ (half_pos hA).ne'] at hh
  unfold Data.priceAverage at *
  rw [← integral_sub (hi u) (hi s),← Real.norm_eq_abs]
  simp_rw [← mul_sub]
  exact hh

end
end LSV.Calibration.V5
