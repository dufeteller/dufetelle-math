/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Core
import LSV.Direct.Budgets
import LSV.Interval.StrongSubsequence

/-!
# One subsequence of joint laws at every positive maturity

Extract on the countable set of rational times in the compact set of
probabilities. The corrected moment equation transfers convergence to
every time for each test in the core. On the compact set of laws these
coordinates define an embedding, so no additional extraction depending
on time is needed.
-/

/-! ## Extraction on the interior coordinates -/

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
  (B : Bounds P D) (A : Target d)
  {M : ℝ} (hM : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M)

theorem predicted_bound (n : ℕ) (j : Fin (n+1)) {f : InteriorTest d} (hf : φ j.val = f.ambient)
    {s t : ℝ} (hs : s ∈ Icc (S.W n).τ d.T)
    (ht : t ∈ Icc (S.W n).τ d.T) (hst : s ≤ t) :
    |S.predicted n j t - S.predicted n j s| ≤ f.speed B A * (t-s) := by
  have hh (r : ℝ) : ‖S.velocity n j r‖ ≤ f.speed B A := by
    unfold velocity Window.planeRhs planePrefix
    rw [hf]
    exact (S.W n).component_bound Q B A (fun _ => f) r (S.θ n r) j
  unfold predicted
  rw [add_sub_add_left_eq_sub,primitive_increment (S.velocity_integrable n j) hs ht hst,
    ← Real.norm_eq_abs]
  have hv := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc s t)) (ae_of_all _ hh)
  rwa [Measure.real,Measure.restrict_apply_univ, ← Measure.real,volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hst)] at hv

variable (J : PlaneTest.Complete φ)

include hM in
theorem moment_modulus (i : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ d.T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, dist ((J.ψ i).value (S.law q n t)) ((J.ψ i).value (S.law q n s)) <
      (J.ψ i).speed B A * (t-s) + 2*ε := by
  filter_upwards [S.starts.eventually (gt_mem_nhds hs),eventually_ge_atTop (J.idx i),
    S.balance_error q hM ε hε] with n hn hi he
  let j : Fin (n+1) := ⟨J.idx i,Nat.lt_succ_of_le hi⟩
  have hs' : s ∈ Icc (S.W n).τ d.T := ⟨hn.le,hst.trans ht⟩
  have ht' : t ∈ Icc (S.W n).τ d.T := ⟨hn.le.trans hst,ht⟩
  have ha := S.predicted_bound B A n j (J.sub i) hs' ht' hst
  have hj : φ j.val = (J.ψ i).ambient := J.sub i
  have hm (r : ℝ) (hr : r ∈ Icc (S.W n).τ d.T) :
      (J.ψ i).value (S.law q n r) = S.observed q n j r := by
    unfold observed
    rw [hj]
    exact S.law_moment q n hr (J.ψ i).ambient
  rw [Real.dist_eq,hm _ ht',hm _ hs',abs_lt]
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_lt.mp (he j t ht')).1,(abs_lt.mp (he j t ht')).2,
    (abs_lt.mp (he j s hs')).1,(abs_lt.mp (he j s hs')).2]

include hM B A J in
theorem law_subsequence
    (hQ : ContinuousOn Q (Icc 0 d.T)) (hμ : d.Lives μ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ t ∈ Ioc 0 d.T,
      ∃ ν : ProbabilityMeasure (ℝ × ℝ), d.Lives ν ∧
        Tendsto (fun n => S.law q (σ n) t) atTop (𝓝 ν) := by
  obtain ⟨K,hK,_,hl,hu⟩ := S.compact_laws q hQ hμ hM
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U (n : ℕ) (s : ℚ) : K := ⟨S.law q n s,hu n s⟩
  obtain ⟨v,σ,hσ,hv⟩ := CompactSpace.tendsto_subseq U
  refine ⟨σ,hσ,fun t ht => ?_⟩
  suffices hh : ∀ i, CauchySeq (fun n => (J.ψ i).value (S.law q (σ n) t)) by
    obtain ⟨ν,hν,h⟩ := J.dense.converges P hK hl (fun n => hu (σ n) t) hh
    exact ⟨ν,hl _ hν,h⟩
  intro i
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let k := (J.ψ i).speed B A
  let δ := (ε/8)/(|k|+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s,hs,hst⟩ := exists_rat_btwn (max_lt ht.1 (sub_lt_self t hd))
  obtain ⟨hs₀,hs'⟩ := max_lt_iff.mp hs
  have hk : k * (t-s) < ε/8 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < |k|+1)).mp
      (show t-s < δ by linarith)
    linarith [mul_le_mul_of_nonneg_right (le_abs_self k) (sub_nonneg.mpr hst.le)]
  have he := hσ.tendsto_atTop.eventually
    (S.moment_modulus q B A hM J i hs₀ hst.le ht.2 (show 0 < ε/16 by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let F (t : ℝ) (n : ℕ) := (J.ψ i).value (S.law q (σ n) t)
  have hv' : Tendsto (F s) atTop (𝓝 ((J.ψ i).value (v s).val)) :=
    ((J.ψ i).continuous_value.comp continuous_subtype_val).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp hv s)
  obtain ⟨M,hM'⟩ := Metric.cauchySeq_iff.mp hv'.cauchySeq (ε/2) (by positivity)
  have hn (n : ℕ) (h : N ≤ n) : dist (F t n) (F s n) < ε/4 := by
    exact (hN n h).trans (show k * (t-s) + 2*(ε/16) < ε/4 by linarith)
  refine ⟨max N M,fun m hm n hn' => ?_⟩
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn'
  calc
    _ ≤ dist (F t m) (F s m) + dist (F s m) (F t n) := dist_triangle _ _ _
    _ ≤ dist (F t m) (F s m) + (dist (F s m) (F s n) + dist (F s n) (F t n)) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by rw [dist_comm (F s n)]; linarith [hn m hm₁,hn n hn₁,hM' m hm₂ n hn₂]

end PlaneSequence
end
end LSV.Interval

/-! ## Strong convergence at a fixed smoothing scale -/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff Convolution
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → PlaneTest d} {L : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)

def smoothed (k n : ℕ) := spatialMollification k (d.extended (S.density q n))

theorem smoothed_law (k n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) (z : ℝ × ℝ) :
    S.smoothed q k n (t,z) = smoothLaw k (S.law q n t) z := by
  change lsvMollify k (fun y => d.extended (S.density q n) (t,y)) z = _
  rw [lsvMollify_eq_right,convolution_def,smoothLaw,S.law_eq q n ht,Model.sliceLaw,
    integral_withDensity_ofReal _ _ (Model.slice_measurable (S.measurable q n) t).aemeasurable
      (ae_of_all _ fun _ => S.nonnegative q _ _)]
  exact d.extended_average (S.density q n) t (fun y => lsvKernel k (z-y))

theorem smoothed_bound (k n : ℕ) (t : ℝ) : (∫ z, S.smoothed q k n (t,z)) ≤ 1 := by
  by_cases ht : t ∈ Icc (S.W n).τ d.T
  · simp_rw [S.smoothed_law q k n ht]
    exact (smoothLaw_mass k _).2.le
  have he (z : ℝ × ℝ) : d.extended (S.density q n) (t,z) = 0 := by
    by_cases hz : z ∈ d.band <;>
      simp [Model.extended,hz,Model.slice,density,Window.joint,ht]
  simp [smoothed,spatialMollification,lsvMollify_eq_right,convolution_def,he]

theorem smoothed_limit {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (h : ∀ t ∈ Ioc 0 d.T, ∃ ν : ProbabilityMeasure (ℝ × ℝ), d.Lives ν ∧
      Tendsto (fun n => S.law q (σ n) t) atTop (𝓝 ν)) (k : ℕ) :
    ∃ g : Point → ℝ, Integrable g d.ambient ∧
      Tendsto (fun n => ∫ z, |S.smoothed q k (σ n) z - g z| ∂d.ambient) atTop (𝓝 0) := by
  have hm (n : ℕ) := d.extended_measurable (S.measurable q (σ n))
  have hi (n : ℕ) := d.extended_integrable (S.integrable_density q (σ n))
  refine slice_convergence d (fun n => S.smoothed q k (σ n))
    (fun n => spatialMollification_measurable k _ (hm n))
    (fun n => spatialMollification_integrable d.clock k _ (hm n) (hi n))
    (fun n z => lsvMollify_nonneg k _ (ae_of_all _ fun _ =>
      d.extended_nonnegative (S.nonnegative q (σ n)) _) z.2)
    (fun n => S.smoothed_bound q k (σ n)) ?_
  intro t ht
  obtain ⟨ν,_,hν⟩ := h t ht
  have he := hσ.tendsto_atTop.eventually (S.starts.eventually (gt_mem_nhds ht.1))
  refine ⟨smoothLaw k ν,(smoothLaw_mass k ν).1,(smoothLaw_mass k ν).2,fun z => ?_,?_⟩
  · apply (smoothLaw_tendsto k hν z).congr'
    filter_upwards [he] with n hn
    exact (S.smoothed_law q k (σ n) ⟨hn.le,ht.2⟩ z).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    simp_rw [S.smoothed_law q k (σ n) (t := t) ⟨hn.le,ht.2⟩]
    exact (smoothLaw_mass k _).2.symm

end PlaneSequence
end
end LSV.Interval

/-! ## Removal of spatial smoothing -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

private theorem density_distance {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f g : α → ℝ} (hf : Integrable f m) (hg : Integrable g m) :
    dist (hf.toL1 f) (hg.toL1 g) = ∫ z, |f z - g z| ∂m := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1,hg.coeFn_toL1] with x hx hx'
  simp only [Real.dist_eq,hx,hx']

variable {d : Model} {P : Potential d} {D : Directions d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → PlaneTest d} {L : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)

def SmoothingBound : Prop := ∀ ε > (0:ℝ), ∃ k : ℕ, ∀ n : ℕ,
  (∫ z, |S.smoothed q k n z - d.extended (S.density q n) z| ∂d.ambient) ≤ ε

theorem strong_of_smoothing (B : Bounds P D) (A : Target d)
    (hφ : PlaneTest.Complete φ) (hQ : ContinuousOn Q (Icc 0 d.T)) (hμ : d.Lives μ)
    {M : ℝ} (hM : S.Estimates q M) (hb : S.SmoothingBound q) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ p : Cylinder → ℝ, Integrable p d.cylinder ∧
      Tendsto (fun n => ∫ z, |S.density q (σ n) z - p z| ∂d.cylinder) atTop (𝓝 0) := by
  have he (n : ℕ) (t : ℝ) (ht : t ∈ Icc (S.W n).τ d.T) :
      S.energy n t ≤ M - offset P L := le_sub_iff_add_le.mpr (hM.energy n t ht)
  obtain ⟨σ,hσ,h⟩ := S.law_subsequence q B A he hφ hQ hμ
  let f (n : ℕ) := S.density q (σ n)
  have hi (n : ℕ) : Integrable (f n) d.cylinder := S.integrable_density q _
  let F (n : ℕ) := (hi n).toL1 (f n)
  have hc : CauchySeq F := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := hb (ε/4) (by positivity)
    obtain ⟨g,hg,hg'⟩ := S.smoothed_limit q hσ h k
    let G := hg.toL1 g
    let a (n : ℕ) := (d.extended_integrable (hi n)).toL1 (d.extended (f n))
    have hed (n m : ℕ) : dist (F n) (F m) = dist (a n) (a m) := by
      unfold F a
      rw [density_distance,density_distance,d.extended_distance]
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (hg'.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
    have hh (n : ℕ) (hn : N ≤ n) : dist (a n) G < ε/2 := by
      have hj : Integrable (S.smoothed q k (σ n)) d.ambient :=
        spatialMollification_integrable d.clock k _ (d.extended_measurable (S.measurable q _))
          (d.extended_integrable (hi n))
      apply lt_of_le_of_lt (dist_triangle _ (hj.toL1 _) _)
      rw [dist_comm (a n)]
      unfold a G
      rw [density_distance,density_distance]
      exact (add_lt_add_of_le_of_lt (hk (σ n)) (hN n hn)).trans_eq (by ring)
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [hed]
    exact (dist_triangle_right _ _ G).trans_lt ((add_lt_add (hh m hm) (hh n hn)).trans_eq
      (by ring))
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨σ,hσ,p,L1.integrable_coeFn p,?_⟩
  have hd : Tendsto (fun n => dist (F n) p) atTop (𝓝 0) := by
    simpa only [dist_self] using hp.dist (tendsto_const_nhds (x := p))
  apply hd.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [(hi n).coeFn_toL1] with z hz
  exact (Real.dist_eq _ _).trans (congrArg (fun r : ℝ => |r-p z|) hz)

end PlaneSequence
end
end LSV.Interval
