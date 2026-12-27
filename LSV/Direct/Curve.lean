/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.CurrentLimit
import LSV.Interval.CurveRecovery

/-!
# The planar moment identities and the continuous probability curve

At a fixed rank the price density cancels inside the conditional quotient.
After strong convergence the identities extend to every maturity.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {φ : ℕ → PlaneTest d} {L : ℝ} {pn : ℕ → Cylinder → ℝ} {p : Cylinder → ℝ}

namespace Window
variable {ι : Type*} [Fintype ι] (W : Window P ι) (q : PriceDensity d.T Q) (θ : ℝ → ι → ℝ)
  {t : ℝ} (ht : t ∈ Icc W.τ d.T)

include ht in
theorem integrated_plane (j : FluxKind) (k : PlaneTest d) :
    d.total (k.contribution (W.joint q θ) j) t = W.fieldCol Q j k t (θ t) := by
  unfold Model.total PlaneTest.contribution point fieldCol
  rw [← q.law t (W.live ht),
    integral_withDensity_ofReal _ _ (q.continuous _ (W.live ht)).measurable.aemeasurable
      (ae_of_all _ fun x => (q.positive _ (W.live ht) x).le)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [pairCol, W.time_eq ht, ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only
  rw [W.joint_current q θ ht, mul_left_comm]
  rfl

include ht in
theorem plane_rate_eq_rhs (B : Bounds P D) (A : Target d) (φ : ι → PlaneTest d) (i : ι) :
    (φ i).rate B A (W.joint q θ) t = W.planeRhs Q φ t (θ t) i := by
  rw [(W.plane_generator Q B A φ t (θ t) i).2,PlaneTest.rate]
  simp only [W.integrated_plane q θ ht]

theorem plane_off_rate (hs : t ∉ Icc W.τ d.T) (B : Bounds P D) (A : Target d) (f : PlaneTest d) :
    f.rate B A (W.joint q θ) t = 0 := by
  simp [PlaneTest.rate,Model.total,PlaneTest.contribution,W.off_current q θ hs]

end Window

def PlaneTest.rhs (f : PlaneTest d) (B : Bounds P D) (A : Target d)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (p : Cylinder → ℝ) (t : ℝ) :=
  (∫ z, f.φ z ∂(μ : Measure (ℝ × ℝ))) + ∫ s in Ioc 0 t, f.rate B A p s

theorem Strong.plane_slices (H : Strong d.cylinder pn p) (f : PlaneTest d) :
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

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)
  (B : Bounds P D) (A : Target d)

theorem prediction_eq (n : ℕ) (i : Fin (n+1)) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T)
    (hi : IntegrableOn ((φ i.val).rate B A (S.density q n)) (Icc 0 d.T)) :
    S.predicted n i t = (φ i.val).rhs B A μ (S.density q n) t := by
  let g := (φ i.val).rate B A (S.density q n)
  have hz : (∫ s in Ioc 0 (S.W n).τ, g s) = 0 := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    exact (S.W n).plane_off_rate q (S.θ n) (fun h => hs.2.not_ge h.1) B A _
  have h₀ : (S.W n).τ ∈ Icc 0 d.T := ⟨(S.W n).hτ.1.le,(S.W n).hτ.2⟩
  have he := primitive_increment hi h₀ ⟨h₀.1.trans ht.1,ht.2⟩ ht.1
  rw [hz,sub_zero] at he
  unfold predicted PlaneTest.rhs
  rw [he]
  refine congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_)
  exact ((S.W n).plane_rate_eq_rhs q (S.θ n) (show s ∈ Icc (S.W n).τ d.T from
    ⟨hs.1.le,hs.2.trans ht.2⟩) B A (planePrefix φ n) i).symm

variable {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
  (H : DensityLimit P (fun n => S.density q (σ n)) p)
  {M : ℝ} (hM : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M)

include hσ H hM in
theorem test_uniform (k : ℕ) :
    TendstoUniformlyOn (fun n t => (φ k).value (S.law q (σ n) t))
      ((φ k).rhs B A μ p) atTop (Icc 0 d.T) := by
  have hr := H.plane_rates B A (φ k)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hσ.eventually (eventually_ge_atTop k),
    hσ.eventually (S.balance_error q hM (ε/2) (half_pos hε)),
    Metric.tendstoUniformlyOn_iff.mp hr.2.2 _ (half_pos hε)] with n hn h h'
  intro t ht
  apply lt_of_le_of_lt (dist_triangle _ ((φ k).rhs B A μ (S.density q (σ n)) t) _)
  rw [← add_halves ε]
  apply add_lt_add
  · rw [PlaneTest.rhs,PlaneTest.rhs,dist_add_left]
    exact h' t ht
  by_cases hw : t ∈ Icc (S.W (σ n)).τ d.T
  · let i : Fin (σ n + 1) := ⟨k,Nat.lt_succ_of_le hn⟩
    have he := h i t hw
    rw [S.prediction_eq q B A _ i hw (hr.2.1 n)] at he
    rw [dist_comm,Real.dist_eq,PlaneTest.value,S.law_moment q _ hw]
    exact he
  have hz : (∫ s in Ioc 0 t, (φ k).rate B A (S.density q (σ n)) s) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    exact (S.W (σ n)).plane_off_rate q (S.θ (σ n))
      (fun hh => hw ⟨hh.1.trans hs.2,ht.2⟩) B A _
  unfold law
  erw [dite_eq_right hw,PlaneTest.rhs,hz,add_zero,PlaneTest.value,dist_self]
  exact half_pos hε

include hσ H hM in
theorem test_limit (k : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 d.T) :
    Tendsto (fun n => (φ k).slice (S.density q (σ n)) t) atTop
      (𝓝 ((φ k).rhs B A μ p t)) := by
  refine ((S.test_uniform q B A hσ H hM k).tendsto_at ⟨ht.1.le,ht.2⟩).congr' ?_
  filter_upwards [(S.starts.comp hσ).eventually (gt_mem_nhds ht.1)] with n hn
  exact S.law_moment q _ ⟨hn.le,ht.2⟩ (φ k)

include hσ H hM in
theorem slice_balance :
    ∀ᵐ t ∂d.clock, ∀ k : ℕ, (φ k).slice p t = (φ k).rhs B A μ p t := by
  apply ae_all_iff.mpr
  intro k
  obtain ⟨r,hr,ha⟩ := H.strong.plane_slices (φ k)
  filter_upwards [ha,d.ae_clock] with t hl ht
  exact tendsto_nhds_unique hl ((S.test_limit q B A hσ H hM k t ht).comp hr.tendsto_atTop)
end PlaneSequence

theorem DensityLimit.plane_rhs_continuous (H : DensityLimit P pn p) (B : Bounds P D)
    (A : Target d) (μ : ProbabilityMeasure (ℝ × ℝ)) (f : PlaneTest d) :
    ContinuousOn (f.rhs B A μ p) (Icc 0 d.T) := by
  have hi := (H.plane_rates B A f).1
  rw [← uIcc_of_le d.T_pos.le] at hi
  have hh := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le d.T_pos.le] at hh
  unfold PlaneTest.rhs
  apply continuousOn_const.add
  exact hh.congr fun s hs => (intervalIntegral.integral_of_le hs.1).symm

theorem PlaneTest.Core.recover (hφ : PlaneTest.Core φ) (P : Potential d)
    {K : Set (ProbabilityMeasure (ℝ × ℝ))} (hK : IsCompact K) (hμ : μ ∈ K)
    (hl : ∀ ν ∈ K, d.Lives ν) (F : ℝ → ℕ → ℝ)
    (hc : ContinuousOn F (Icc 0 d.T)) (h₀ : ∀ i, (φ i).value μ = F 0 i)
    (h : ∀ t ∈ Ioc 0 d.T, ∃ u : ℕ → ProbabilityMeasure (ℝ × ℝ),
      (∀ n, u n ∈ K) ∧ ∀ i, Tendsto (fun n => (φ i).value (u n)) atTop (𝓝 (F t i))) :
    ∃ C : ℝ → ProbabilityMeasure (ℝ × ℝ), ContinuousOn C (Icc 0 d.T) ∧ C 0 = μ ∧
      (∀ t, d.Lives (C t)) ∧ ∀ t ∈ Icc 0 d.T, ∀ i, (φ i).value (C t) = F t i := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let G (ν : K) (i : ℕ) := (φ i).value ν.val
  have hG : Continuous G :=
    continuous_pi fun i => (φ i).continuous_value.comp continuous_subtype_val
  have he := hG.isClosedEmbedding (fun u v huv => Subtype.ext (hφ.separates P
    (hl _ u.property) (hl _ v.property) (congrFun huv)))
  have hr (t : ℝ) : ∃ ν : K, t ∈ Icc 0 d.T → G ν = F t := by
    by_cases ht : t ∈ Icc 0 d.T
    · rcases ht.1.eq_or_lt with h' | h'
      · subst t
        exact ⟨⟨μ,hμ⟩,fun _ => funext h₀⟩
      obtain ⟨u,hu,ht'⟩ := h t ⟨h',ht.2⟩
      let v (n : ℕ) : K := ⟨u n,hu n⟩
      have hv : Tendsto (fun n => G (v n)) atTop (𝓝 (F t)) := tendsto_pi_nhds.mpr ht'
      obtain ⟨ν,hν⟩ := he.isClosed_range.mem_of_tendsto hv
        (Eventually.of_forall fun n => mem_range_self (v n))
      exact ⟨ν,fun _ => hν⟩
    exact ⟨⟨μ,hμ⟩,fun h' => (ht h').elim⟩
  choose v hv using hr
  have hvc : ContinuousOn v (Icc 0 d.T) :=
    he.isEmbedding.continuousOn_iff.mpr (hc.congr fun _ ht => hv _ ht)
  have he₀ : v 0 = ⟨μ,hμ⟩ :=
    he.injective ((hv 0 ⟨le_rfl,d.T_pos.le⟩).trans (funext h₀).symm)
  exact ⟨fun t => (v t).val,continuous_subtype_val.comp_continuousOn hvc,
    congrArg Subtype.val he₀,fun t => hl _ (v t).property,fun t ht i => congrFun (hv t ht) i⟩

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)
  (B : Bounds P D) (A : Target d)
  {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
  (H : DensityLimit P (fun n => S.density q (σ n)) p)
  {M : ℝ} (hM : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M)

include hσ H in
theorem slice_projection (hp : Measurable p) (h₀ : ∀ z, 0 ≤ p z) :
    ∀ᵐ t ∂d.clock, (d.sliceLaw p t).map Prod.fst = (Q t : Measure ℝ) := by
  have hh : ∀ᵐ w ∂d.base, ∀ᶠ n in atTop, d.marginal (S.density q (σ n)) w = q.q w := by
    rw [d.base_eq]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae d.ae_clock] with w hw
    exact hσ.eventually ((S.eventually_calibrated q w.1 hw).mono fun _ h => h.2 w.2)
  filter_upwards [H.price_density q.q hh,d.slice_integrable H.strong.1,d.ae_clock] with t he hi ht
  rw [d.slice_marginal hp hi (ae_of_all _ fun _ => h₀ _),← q.law t ht]
  exact withDensity_congr_ae (he.mono fun _ hx => congrArg ENNReal.ofReal hx)

/-! ## Uniform convergence for bounded continuous tests on the open strip -/

def state (d : Model) : Set (ℝ × ℝ) := {z | z.2 ∈ d.I}

theorem state_open (d : Model) : IsOpen (state d) :=
  d.isOpen.preimage continuous_snd

open scoped Classical in
def into_state (d : Model) (z : ℝ × ℝ) : state d :=
  if h : z ∈ state d then ⟨z,h⟩ else ⟨(0,d.anchor),d.anchor_mem⟩

theorem state_measurable (d : Model) : Measurable (into_state d) := by
  classical
  exact Measurable.dite (f := id) (g := fun _ => (⟨(0,d.anchor),d.anchor_mem⟩ : state d))
    measurable_id measurable_const (state_open d).measurableSet

def on_state (d : Model) (ν : ProbabilityMeasure (ℝ × ℝ)) :=
  ν.map (into_state d)

theorem state_limit {u : ℕ → ProbabilityMeasure (ℝ × ℝ)} (hu : ∀ n, d.Lives (u n))
    (hμ : d.Lives μ) (h : Tendsto u atTop (𝓝 μ)) :
    Tendsto (fun n => on_state d (u n)) atTop (𝓝 (on_state d μ)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  have he (ν : ProbabilityMeasure (ℝ × ℝ)) (hl : d.Lives ν) :
      (on_state d ν : Measure (state d)) G =
        (ν : Measure (ℝ × ℝ)) (Subtype.val '' G) := by
    rw [on_state,ProbabilityMeasure.toMeasure_map,Measure.map_apply
      (state_measurable d) hG.measurableSet]
    apply measure_congr
    filter_upwards [hl] with z hz
    have hz' : z ∈ state d := hz
    simp only [mem_preimage,into_state,dite_eq_left hz']
    exact propext ⟨fun h => ⟨⟨z,hz'⟩,h,rfl⟩,by rintro ⟨⟨w,hw⟩,hg,rfl⟩; exact hg⟩
  rw [he μ hμ]
  have hseq := fun n => he (u n) (hu n)
  simp_rw [hseq]
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    ((state_open d).isOpenMap_subtype_val _ hG)

include hσ H hM in
/-- Uniform convergence in maturity, even for observables without a
continuous extension to the boundary. The curve before the active slab
is filled with the initial law, and no continuity at the splice is used. -/
theorem uniform_laws (hφ : PlaneTest.Core φ) (hQ : ContinuousOn Q (Icc 0 d.T))
    (hμ : d.Lives μ) {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
    (hc : ContinuousOn C (Icc 0 d.T)) (hl : ∀ t, d.Lives (C t))
    (he : ∀ t ∈ Icc 0 d.T, ∀ k, (φ k).value (C t) = (φ k).rhs B A μ p t)
    (f : BoundedContinuousFunction (state d) ℝ) :
    TendstoUniformlyOn
      (fun n t => ∫ z, f z ∂(on_state d (S.law q (σ n) t) : Measure (state d)))
      (fun t => ∫ z, f z ∂(on_state d (C t) : Measure (state d))) atTop (Icc 0 d.T) := by
  obtain ⟨K,hK,_,hk,hu⟩ := S.compact_laws q hQ hμ hM
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  by_contra hb
  obtain ⟨r,hr,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hb)
  push Not at hbad
  choose t ht ht' using hbad
  let v (i : ℕ) := S.law q (σ (r i)) (t i)
  obtain ⟨w,hw,j,hj,hlim⟩ := (isCompact_Icc.prod hK).tendsto_subseq
    (x := fun n => (t n,v n)) (fun n => ⟨ht n,hu _ _⟩)
  have hc' : Tendsto (fun n => C (t (j n))) atTop (𝓝 (C w.1)) :=
    (hc w.1 hw.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_fst.tendsto w).comp hlim,Eventually.of_forall fun n => ht (j n)⟩)
  have hv : Tendsto (fun n => v (j n)) atTop (𝓝 w.2) := (continuous_snd.tendsto w).comp hlim
  have heq : C w.1 = w.2 := by
    refine hφ.separates P (hl _) (hk _ hw.2) fun k => ?_
    have hdist := (((φ k).continuous_value.tendsto _).comp hc').dist
      (((φ k).continuous_value.tendsto _).comp hv)
    refine dist_eq_zero.mp (tendsto_nhds_unique hdist ?_)
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    have ha := Metric.tendstoUniformlyOn_iff.mp (S.test_uniform q B A hσ H hM k) δ hδ
    filter_upwards [(hr.comp hj.tendsto_atTop).eventually ha] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    change dist ((φ k).value (C (t (j n)))) ((φ k).value (v (j n))) < δ
    rw [he _ (ht (j n)) k]
    exact hn _ (ht (j n))
  rw [← heq] at hv
  have I := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have h₁ := (I.tendsto _).comp (state_limit (fun _ => hl _) (hl _) hc')
  have h₂ := (I.tendsto _).comp (state_limit (fun _ => hk _ (hu _ _)) (hl _) hv)
  have hδ := (h₁.dist h₂).eventually (gt_mem_nhds (show dist _ _ < ε by
    rw [dist_self]; exact hε))
  obtain ⟨n,hn⟩ := hδ.exists
  exact not_lt_of_ge (ht' (j n)) hn

include hσ H hM in
theorem calibration_of_uniform (hφ : PlaneTest.Core φ) (hQ : ContinuousOn Q (Icc 0 d.T))
    (hμ : d.Lives μ) {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
    (hc : ContinuousOn C (Icc 0 d.T)) (hl : ∀ t, d.Lives (C t))
    (he : ∀ t ∈ Icc 0 d.T, ∀ k, (φ k).value (C t) = (φ k).rhs B A μ p t)
    (hc₀ : C 0 = μ) (hQ₀ : Q 0 = μ.map Prod.fst) :
    ∀ t ∈ Icc 0 d.T, (C t).map Prod.fst = Q t := by
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    rw [hc₀,hQ₀]
  have hw : Tendsto (fun n => on_state d (S.law q (σ n) t)) atTop
      (𝓝 (on_state d (C t))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f =>
      (S.uniform_laws q B A hσ H hM hφ hQ hμ hc hl he f).tendsto_at ht
  let X : state d → ℝ := fun z => z.val.1
  have hx : Continuous X := continuous_fst.comp continuous_subtype_val
  have hid (ν : ProbabilityMeasure (ℝ × ℝ)) (hv : d.Lives ν) :
      (on_state d ν).map X = ν.map Prod.fst := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [on_state,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,Measure.map_map hx.measurable (state_measurable d)]
    apply Measure.map_congr
    filter_upwards [hv] with z hz
    simp only [Function.comp_apply,into_state,dite_eq_left (show z ∈ state d from hz)]
    rfl
  rw [← hid _ (hl _)]
  refine tendsto_nhds_unique (((ProbabilityMeasure.continuous_map hx).tendsto _).comp hw)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hσ.eventually (S.eventually_calibrated q t ⟨h,ht.2⟩),
    (S.starts.comp hσ).eventually (gt_mem_nhds h)] with n hn hn'
  have heq := S.law_eq q (σ n) ⟨hn'.le,ht.2⟩
  have hs : d.Lives (S.law q (σ n) t) := by
    rw [Model.Lives,heq]
    exact d.slice_lives _ _
  change Q t = (on_state d (S.law q (σ n) t)).map X
  rw [hid _ hs]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,heq]
  exact hn.1.symm

include hσ H hM in
theorem recover (hφ : PlaneTest.Core φ) (hQ : ContinuousOn Q (Icc 0 d.T))
    (hQ₀ : Q 0 = μ.map Prod.fst) (hμ : d.Lives μ)
    (hp : Measurable p) (h₀ : ∀ z, 0 ≤ p z) :
    ∃ C : ℝ → ProbabilityMeasure (ℝ × ℝ), ContinuousOn C (Icc 0 d.T) ∧ C 0 = μ ∧
      (∀ t, d.Lives (C t)) ∧ (∀ t ∈ Icc 0 d.T, (C t).map Prod.fst = Q t) ∧
      (∀ᵐ t ∂d.clock, (C t : Measure (ℝ × ℝ)) = d.sliceLaw p t) ∧
      ∀ t ∈ Icc 0 d.T, ∀ i, (φ i).value (C t) = (φ i).rhs B A μ p t := by
  obtain ⟨K,hK,hm,hl,hh⟩ := S.compact_laws q hQ hμ hM
  let F (t : ℝ) (i : ℕ) := (φ i).rhs B A μ p t
  have hc : ContinuousOn F (Icc 0 d.T) := continuousOn_pi.mpr fun i =>
    H.plane_rhs_continuous B A μ (φ i)
  have he (i : ℕ) : (φ i).value μ = F 0 i := by
    simp [F,PlaneTest.rhs,PlaneTest.value]
  have hr (t : ℝ) (ht : t ∈ Ioc 0 d.T) : ∃ u : ℕ → ProbabilityMeasure (ℝ × ℝ),
      (∀ n, u n ∈ K) ∧ ∀ i, Tendsto (fun n => (φ i).value (u n)) atTop (𝓝 (F t i)) := by
    exact ⟨fun n => S.law q (σ n) t,fun n => hh _ _,fun i =>
      (S.test_uniform q B A hσ H hM i).tendsto_at ⟨ht.1.le,ht.2⟩⟩
  obtain ⟨C,hC,hC₀,hl',hF⟩ := hφ.recover P hK hm hl F hc he hr
  have hlaw : ∀ᵐ t ∂d.clock, (C t : Measure (ℝ × ℝ)) = d.sliceLaw p t := by
    filter_upwards [S.slice_projection q hσ H hp h₀,S.slice_balance q B A hσ H hM,
      ae_restrict_mem measurableSet_Icc] with t ht hb ht'
    have hprob : IsProbabilityMeasure (d.sliceLaw p t) := by
      have ht₁ := congrArg (fun m : Measure ℝ => m univ) ht
      simp only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
        measure_univ] at ht₁
      exact ⟨ht₁⟩
    let ν : ProbabilityMeasure (ℝ × ℝ) := ⟨d.sliceLaw p t,hprob⟩
    have hu : C t = ν := by
      refine hφ.separates P (hl' t) (d.slice_lives p t) (fun i => (hF t ht' i).trans ?_)
      change (φ i).rhs B A μ p t = ∫ z, (φ i).φ z ∂d.sliceLaw p t
      rw [Model.sliceLaw,integral_withDensity_ofReal _ _
        (Model.slice_measurable hp t).aemeasurable (ae_of_all _ fun _ => h₀ _)]
      exact (hb i).symm
    rw [hu]
    rfl
  exact ⟨C,hC,hC₀,hl',S.calibration_of_uniform q B A hσ H hM hφ hQ hμ hC hl' hF hC₀ hQ₀,
    hlaw,hF⟩

end PlaneSequence
end
end LSV.Interval
