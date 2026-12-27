/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Hypotheses
import LSV.Interval.InitialEstimate

/-!
# Entry bound for arbitrary initial data (Lemma 3)

Adapt the interval argument to the integrable envelope (5). Split the
penalty in half to pay for the change in moments. The estimate holds along
any positive sequence of dates, even for unbounded dual parameters.
The interval localization and dominated convergence arguments adapt
LSV.Interval.InitialLimit and LSV.Interval.InitialProjection.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {ι : Type*} [Fintype ι]

structure Stage (P : Potential d) (ι : Type*) where
  test : ι → (ℝ × ℝ →ᵇ ℝ)
  L : ℝ
  positive : 0 < L
  large : P.rate * d.T^2 ≤ L
  t : ℝ
  ht : t ∈ Ioc 0 d.T

namespace Stage
variable (A : Stage P ι)

def exponent (θ : ι → ℝ) (x y : ℝ) :=
  ((∑ i, θ i * A.test i (x,y)) - A.L * P.U (A.t,y)) / A.t^2

def psi (θ : ι → ℝ) (x : ℝ) :=
  A.t^2 * log (∫ y in d.I, exp (A.exponent θ x y))

def trial (ε : ℝ) (θ v : ι → ℝ) (x : ℝ) :=
  (∑ i, θ i * v i) - ε / 2 * (∑ i, (θ i)^2) - A.psi θ x

def loss (ε : ℝ) (v : ι → ℝ) (x y : ℝ) :=
  A.L * P.U (A.t,y) + ∑ i, (v i - A.test i (x,y))^2 / (2*ε)

def cap (θ : ι → ℝ) := exp ((∑ i, |θ i| * ‖A.test i‖) / A.t^2)

theorem measurable_exp (θ : ι → ℝ) :
    Measurable (fun z : ℝ × ℝ => exp (A.exponent θ z.1 z.2)) := by
  have hm := P.mU
  have ht (i : ι) := (A.test i).continuous
  unfold exponent
  fun_prop

theorem exp_bound (θ : ι → ℝ) (x y : ℝ) (hy : y ∈ d.I) :
    exp (A.exponent θ x y) ≤ A.cap θ * P.G y := by
  have ht := Ioc_subset_Icc_self A.ht
  have hs := sq_pos_of_pos A.ht.1
  have hb : (∑ i, θ i * A.test i (x,y)) ≤ ∑ i, |θ i| * ‖A.test i‖ := by
    refine Finset.sum_le_sum (fun i _ => (le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((A.test i).norm_coe_le_norm _) (abs_nonneg _)
  have he := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A.ht.1.le A.ht.2 2)
    P.rate_pos.le).trans A.large
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.majorant _ ht _ hy) (exp_pos _).le)
  rw [cap,← exp_add,exp_le_exp,exponent,div_le_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
  linarith only [hb,mul_le_mul_of_nonneg_right he (zero_le_one.trans (P.lower _ ht _ hy))]

theorem integrable_exp (θ : ι → ℝ) (x : ℝ) :
    IntegrableOn (fun y => exp (A.exponent θ x y)) d.I := by
  have hm := (A.measurable_exp θ).comp (measurable_const (a := x) |>.prodMk measurable_id)
  refine (P.integrable.const_mul (A.cap θ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact A.exp_bound θ x y hy

theorem trial_interval {ε : ℝ} (hε : 0 < ε) (v θ : ι → ℝ) (x : ℝ)
    {l r C : ℝ} (hlr : l < r) (hI : Ioo l r ⊆ d.I)
    (hl : ∀ y ∈ Ioo l r, A.loss ε v x y ≤ C) :
    A.trial ε θ v x ≤ C - A.t^2 * log (r-l) := by
  let c := ((∑ i, θ i * v i) - ε / 2 * (∑ i, (θ i)^2) - C) / A.t^2
  have hm := Measure.restrict_mono_set (volume : Measure ℝ) hI
  have hs := sq_pos_of_pos A.ht.1
  have he : ∀ᵐ y ∂volume.restrict (Ioo l r), exp c ≤ exp (A.exponent θ x y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hs.le
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => Interval.square_penalty hε (v i) (A.test i (x,y)) (θ i))
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hh
    have hu := hl y hy
    unfold loss at hu
    linarith
  have hc : IntegrableOn (fun _ : ℝ => exp c) (Ioo l r) := integrableOn_const measure_Ioo_lt_top.ne
  have hz : (r-l) * exp c ≤ ∫ y in d.I, exp (A.exponent θ x y) := by
    have hh := integral_mono_ae hc ((A.integrable_exp θ x).mono_set hI) he
    rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_pos.mpr hlr).le,
      smul_eq_mul] at hh
    exact hh.trans (integral_mono_measure hm (ae_of_all _ fun _ => (exp_pos _).le)
      (A.integrable_exp θ x))
  have hlog := log_le_log (mul_pos (sub_pos.mpr hlr) (exp_pos _)) hz
  rw [log_mul (sub_pos.mpr hlr).ne' (exp_pos _).ne',log_exp] at hlog
  have hscale := mul_le_mul_of_nonneg_left hlog hs.le
  rw [mul_add,show A.t^2 * c = _ from mul_div_cancel₀ _ hs.ne'] at hscale
  unfold trial psi
  linarith

theorem integrable_psi (θ : ι → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable (A.psi θ) ν := by
  let z := fun x => ∫ y in d.I, exp (A.exponent θ x y)
  have hz : Measurable z :=
    ((A.measurable_exp θ).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict d.I)).measurable
  have hh : Measurable (A.psi θ) := measurable_const.mul hz.log
  have hl := d.segment (left_mem_Icc.mpr d.lt.le)
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((P.continuous P.U (by simp)).mono (Set.prod_mono (Subset.refl (Icc 0 d.T)) d.segment))
  let C := A.L * K + ∑ i, ‖A.test i‖^2 / (2*1)
  let a := -(1/2:ℝ) * (∑ i, (θ i)^2) - (C - A.t^2 * log (d.right-d.left))
  let b := A.t^2 * log (A.cap θ * ∫ y in d.I, P.G y)
  refine Integrable.of_bound hh.aestronglyMeasurable (max (-a) b) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have he := A.trial_interval zero_lt_one 0 θ x d.lt
      (Ioo_subset_Icc_self.trans d.segment) (C := C) (by
        intro y hy
        refine add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
          (hK (A.t,y) ⟨Ioc_subset_Icc_self A.ht,Ioo_subset_Icc_self hy⟩)) A.positive.le)
          (Finset.sum_le_sum fun i _ => ?_)
        simp only [Pi.zero_apply,zero_sub,neg_sq]
        rw [← sq_abs]
        gcongr
        exact (A.test i).norm_coe_le_norm _)
    simp only [trial,Pi.zero_apply,mul_zero,Finset.sum_const_zero] at he
    have := le_max_left (-a) b
    unfold a at *
    linarith
  refine le_trans ?_ (le_max_right _ _)
  have : NeZero (volume.restrict d.I) := ⟨fun he => by
    have hw := d.isOpen.measure_pos (volume : Measure ℝ) ⟨d.left,hl⟩
    rw [← Measure.restrict_apply_univ,he] at hw
    simp at hw⟩
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply log_le_log (integral_exp_pos (A.integrable_exp θ x))
  rw [← integral_const_mul]
  exact integral_mono_ae (A.integrable_exp θ x) (P.integrable.const_mul _)
    ((ae_restrict_mem d.isOpen.measurableSet).mono fun y hy => A.exp_bound θ x y hy)

end Stage

/-- A fixed finite-rank system and an arbitrary sequence of positive times. -/
structure Start (P : Potential d) (ι : Type*) where
  test : ι → (ℝ × ℝ →ᵇ ℝ)
  L : ℝ
  hL : 0 < L
  large : P.rate * d.T^2 ≤ L
  t : ℕ → ℝ
  ht : ∀ n, t n ∈ Ioc 0 d.T
  tends : Tendsto t atTop (𝓝 0)

namespace Start
variable (S : Start P ι)

def stage (n : ℕ) : Stage P ι where
  t := S.t n
  ht := S.ht n
  large := S.large
  L := S.L
  positive := S.hL
  test := S.test

def values (w : ℝ × ℝ) (i : ι) := S.test i w

theorem loss_local (ε : ℝ) (w : ℝ × ℝ) (hw : w.2 ∈ d.I)
    (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 w.1)) {C : ℝ} (hC : S.L * P.U (0,w.2) < C) :
    ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ d.I ∧
      ∀ᶠ n in atTop, ∀ y ∈ Ioo l r, (S.stage n).loss ε (S.values w) (x n) y ≤ C := by
  let D : Set ((ℝ × ℝ) × ℝ) := (Icc 0 d.T ×ˢ univ) ×ˢ d.I
  let z : (ℝ × ℝ) × ℝ := ((0,w.1),w.2)
  let F (u : (ℝ × ℝ) × ℝ) := S.L * P.U (u.1.1,u.2) +
    ∑ i, (S.test i w - S.test i (u.1.2,u.2))^2 / (2*ε)
  have hc : ContinuousOn F D := by
    have hu := P.continuous P.U (by simp)
    have hcomp : ContinuousOn (fun u : (ℝ × ℝ) × ℝ => P.U (u.1.1,u.2)) D :=
      hu.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
        (fun _ hz => ⟨hz.1.1,hz.2⟩)
    have hsum : Continuous (fun u : (ℝ × ℝ) × ℝ =>
        ∑ i, (S.test i w - S.test i (u.1.2,u.2))^2 / (2*ε)) := by
      have hh (i : ι) := (S.test i).continuous
      fun_prop
    exact (continuousOn_const.mul hcomp).add hsum.continuousOn
  have hz : z ∈ D := ⟨⟨⟨le_rfl,d.T_pos.le⟩,mem_univ _⟩,hw⟩
  have he : F z < C := by simpa [F,z] using hC
  have hmem : {u | F u < C} ∈ 𝓝[D] z := (hc z hz).preimage_mem_nhdsWithin (gt_mem_nhds he)
  obtain ⟨N,hN,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
  obtain ⟨V,hV,J,hJ,hVJ⟩ := mem_nhds_prod_iff.mp hN
  obtain ⟨l,r,hw',hs⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hJ (d.isOpen.mem_nhds hw))
  refine ⟨l,r,hw'.1.trans hw'.2,fun _ hy => (hs hy).2,?_⟩
  filter_upwards [(S.tends.prodMk_nhds hx).eventually hV] with n hn
  intro y hy
  have hD : ((S.t n, x n),y) ∈ D :=
    ⟨⟨Ioc_subset_Icc_self (S.ht n),mem_univ _⟩,(hs hy).2⟩
  have hlt : F ((S.t n,x n),y) < C := hsub ⟨hVJ ⟨hn,(hs hy).1⟩,hD⟩
  exact hlt.le

/-- Uniform in θ, even along an arbitrary sequence of diverging parameters. -/
theorem trial_eventually {ε : ℝ} (hε : 0 < ε) (w : ℝ × ℝ) (hw : w.2 ∈ d.I)
    (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 w.1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ θ,
      (S.stage n).trial ε θ (S.values w) (x n) < S.L * P.U (0,w.2) + δ := by
  obtain ⟨l,r,hlr,hI,h⟩ := S.loss_local ε w hw x hx
    (C := S.L * P.U (0,w.2) + δ/2) (by linarith)
  have hh : Tendsto (fun n => (S.t n)^2 * log (r-l)) atTop (𝓝 0) := by
    simpa using (S.tends.pow 2).mul_const (log (r-l))
  filter_upwards [h,hh.eventually (lt_mem_nhds (by linarith : -(δ/2) < (0:ℝ)))] with n hn h'
  intro θ
  apply ((S.stage n).trial_interval hε (S.values w) θ (x n) hlr hI hn).trans_lt
  change -(δ/2) < (S.stage n).t^2 * log (r-l) at h'
  linarith

theorem uniform_trial {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n θ w x, (S.stage n).trial ε θ (S.values w) x ≤ C := by
  obtain ⟨l,r,_,hr,hI⟩ := exists_Icc_mem_subset_of_mem_nhds
    (d.isOpen.mem_nhds (d.segment (left_mem_Icc.mpr d.lt.le)))
  have hin := mem_interior_iff_mem_nhds.mpr hr
  rw [interior_Icc] at hin
  have hk : IsCompact (Icc (0:ℝ) d.T ×ˢ Icc l r) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn
    ((P.continuous P.U (by simp)).mono (fun _ hu => ⟨hu.1,hI hu.2⟩))
  let C := S.L * K + ∑ i, (‖S.test i‖ + ‖S.test i‖)^2 / (2*ε)
  refine ⟨C + d.T^2 * |log (r-l)|,?_⟩
  intro n θ w x
  have hb (y : ℝ) (hy : y ∈ Ioo l r) : (S.stage n).loss ε (S.values w) x y ≤ C := by
    have hu : P.U (S.t n,y) ≤ K := (le_abs_self _).trans
      (hK (S.t n,y) ⟨Ioc_subset_Icc_self (S.ht n),Ioo_subset_Icc_self hy⟩)
    refine add_le_add (mul_le_mul_of_nonneg_left hu S.hL.le) (Finset.sum_le_sum fun i _ => ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add ((S.test i).norm_coe_le_norm w) ((S.test i).norm_coe_le_norm (x,y)))) _
  apply ((S.stage n).trial_interval hε (S.values w) θ x (hin.1.trans hin.2)
    (Ioo_subset_Icc_self.trans hI) hb).trans
  have hsq : (S.stage n).t^2 ≤ d.T^2 :=
    pow_le_pow_left₀ (S.ht n).1.le (S.ht n).2 2
  rw [sub_eq_add_neg, ← mul_neg]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg (S.t n)) |>.trans
    (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)))

variable (μ : ProbabilityMeasure (ℝ × ℝ))

def initial (i : ι) := ∫ w, S.test i w ∂(μ : Measure (ℝ × ℝ))

def dual (ε : ℝ) (Q : ℕ → ProbabilityMeasure ℝ) (n : ℕ) (θ m : ι → ℝ) :=
  (∑ i, θ i * m i) - ε / 2 * ∑ i, (θ i)^2 - ∫ x, (S.stage n).psi θ x ∂(Q n : Measure ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  (w : Ω → ℝ × ℝ) (hw : Measurable w)
  (hw₀ : ν.map w = (μ : Measure (ℝ × ℝ)))

include hw hw₀ in
theorem trial_integral (ε : ℝ) (θ : ι → ℝ) (Q : ℕ → ProbabilityMeasure ℝ) (n : ℕ)
    (X : Ω → ℝ) (hX : Measurable X) (hQ : ν.map X = (Q n : Measure ℝ)) :
    let A := S.stage n
    let H := fun ω => A.trial ε θ (S.values (w ω)) (X ω)
    Integrable H ν ∧ (∫ ω, H ω ∂ν) = S.dual ε Q n θ (S.initial μ) := by
  intro A H
  have hi (i : ι) : Integrable (fun ω => θ i * S.test i (w ω)) ν := by
    apply Integrable.const_mul
    apply Integrable.of_bound ((S.test i).continuous.measurable.comp hw).aestronglyMeasurable
      ‖S.test i‖
    exact ae_of_all _ fun ω => (S.test i).norm_coe_le_norm _
  have hsum : Integrable (fun ω => ∑ i, θ i * S.test i (w ω)) ν :=
    integrable_finsetSum _ fun i _ => hi i
  have hp : Integrable (A.psi θ) (ν.map X) := by rw [hQ]; exact A.integrable_psi θ _
  have hpsi : Integrable (fun ω => A.psi θ (X ω)) ν :=
    (integrable_map_measure hp.aestronglyMeasurable hX.aemeasurable).mp
      hp
  let c := ε / 2 * ∑ i, (θ i)^2
  have hleft : Integrable (fun ω => (∑ i, θ i * S.test i (w ω)) - c) ν :=
    hsum.sub (integrable_const _)
  have he : (∫ ω, ∑ i, θ i * S.test i (w ω) ∂ν) = ∑ i, θ i * S.initial μ i := by
    rw [integral_finsetSum _ fun i _ => hi i]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,initial, ← hw₀, integral_map hw.aemeasurable
      (S.test i).continuous.aestronglyMeasurable]
  have hpe : (∫ ω, A.psi θ (X ω) ∂ν) = ∫ x, A.psi θ x ∂(Q n : Measure ℝ) := by
    rw [← hQ, integral_map hX.aemeasurable hp.aestronglyMeasurable]
  refine ⟨hleft.sub hpsi,?_⟩
  change (∫ ω, ((∑ i, θ i * S.test i (w ω)) - c) - A.psi θ (X ω) ∂ν) = _
  rw [integral_sub hleft hpsi,integral_sub hsum (integrable_const _),he,hpe,
    integral_const,probReal_univ,one_smul]
  rfl

include hw hw₀ in
/-- At fixed rank and ε the energy can be made arbitrarily close from
above to the initial potential budget. There is no initial entropy
assumption, no smoothing kernel and no truncation of the factor. -/
theorem frozen_entry (θ : ℕ → ι → ℝ) (hμ : P.Initial μ) {ε : ℝ} (hε : 0 < ε)
    (Q : ℕ → ProbabilityMeasure ℝ) (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (hQ : ∀ n, ν.map (X n) = (Q n : Measure ℝ))
    (hx : ∀ᵐ ω ∂ν, Tendsto (fun n => X n ω) atTop (𝓝 (w ω).1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      S.dual ε Q n (θ n) (S.initial μ) ≤
        S.L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + δ := by
  let H (n : ℕ) (ω : Ω) :=
    (S.stage n).trial ε (θ n) (S.values (w ω)) (X n ω)
  let V (ω : Ω) := S.L * P.U (0,(w ω).2)
  have hV : Measurable (fun z : ℝ × ℝ => P.U (0,z.2)) :=
    P.mU.comp (measurable_const.prodMk measurable_snd)
  have hiV : Integrable V ν :=
    ((integrable_map_measure hV.aestronglyMeasurable hw.aemeasurable).mp
      (by rw [hw₀]; exact hμ.2.2)).const_mul _
  have heV : (∫ ω, V ω ∂ν) = S.L * ∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ)) := by
    unfold V
    rw [integral_const_mul,← hw₀,integral_map hw.aemeasurable hV.aestronglyMeasurable]
  have hI : ∀ᵐ ω ∂ν, (w ω).2 ∈ d.I :=
    ae_of_ae_map (p := fun z => z.2 ∈ d.I) hw.aemeasurable (by rw [hw₀]; exact hμ.1)
  have hH (n : ℕ) : Integrable (H n) ν ∧
      (∫ ω, H n ω ∂ν) = S.dual ε Q n (θ n) (S.initial μ) :=
    S.trial_integral μ ν w hw hw₀ ε (θ n) Q n _ (hX n) (hQ n)
  let R (n : ℕ) (ω : Ω) := max (H n ω - V ω) 0
  obtain ⟨C,hC⟩ := S.uniform_trial hε
  have hm (n : ℕ) : AEStronglyMeasurable (R n) ν :=
    (((hH n).1.aestronglyMeasurable.sub hiV.aestronglyMeasurable).sup
      aestronglyMeasurable_const)
  have hb (n : ℕ) : ∀ᵐ ω ∂ν, ‖R n ω‖ ≤ max C 0 := by
    filter_upwards [hI] with ω hω
    have hu : 0 < V ω := mul_pos S.hL (zero_lt_one.trans_le (P.lower _ ⟨le_rfl,d.T_pos.le⟩ _ hω))
    have hw' : H n ω ≤ C := hC _ _ _ _
    rw [Real.norm_of_nonneg (show 0 ≤ R n ω from le_max_right _ _)]
    exact max_le_max (by linarith) le_rfl
  have ht : ∀ᵐ ω ∂ν, Tendsto (fun n => R n ω) atTop (𝓝 0) := by
    filter_upwards [hI,hx] with ω hω hxω
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le (le_max_right _ _),?_⟩
    intro a ha
    filter_upwards [S.trial_eventually hε (w ω) hω (fun n => X n ω) hxω ha] with n hn
    have hh : H n ω < V ω + a := hn _
    exact max_lt (by linarith) ha
  have hl := tendsto_integral_of_dominated_convergence (μ := ν) (F := R)
    (f := fun _ => (0 : ℝ)) (fun _ => max C 0) hm (integrable_const _) hb ht
  simp only [integral_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hδ)] with n hn
  have hiR : Integrable (R n) ν := Integrable.of_bound (hm n) _ (hb n)
  have hle : H n ≤ V + R n := fun ω => by
    change H n ω ≤ V ω + max (H n ω - V ω) 0
    linarith [le_max_left (H n ω - V ω) 0]
  have he := integral_mono (hH n).1 (hiV.add hiR) hle
  simp only [Pi.add_apply] at he
  rw [integral_add hiV hiR,heV,(hH n).2] at he
  exact he.trans (add_le_add le_rfl (le_of_lt hn))

include hw hw₀ in
/-- Lemma 3, sequential form of (41). The parameter may be chosen at
the optimum, but convergence or even boundedness of the parameter
sequence is unnecessary. The moving moment need only be continuous at zero. -/
theorem entry (θ m : ℕ → ι → ℝ) (hm : Tendsto m atTop (𝓝 (S.initial μ)))
    (hμ : P.Initial μ) {ε : ℝ} (hε : 0 < ε)
    (Q : ℕ → ProbabilityMeasure ℝ) (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (hQ : ∀ n, ν.map (X n) = (Q n : Measure ℝ))
    (hx : ∀ᵐ ω ∂ν, Tendsto (fun n => X n ω) atTop (𝓝 (w ω).1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, S.dual ε Q n (θ n) (m n) ≤
      S.L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + δ := by
  let f (z : ι → ℝ) := ∑ i, (z i - S.initial μ i)^2 / (2*(ε/2))
  have hf : Continuous f := by unfold f; fun_prop
  have ht : Tendsto (fun n => f (m n)) atTop (𝓝 0) := by
    have hz : f (S.initial μ) = 0 := by simp [f]
    rw [← hz]
    exact (hf.tendsto _).comp hm
  filter_upwards [S.frozen_entry μ ν w hw hw₀ θ hμ (half_pos hε) Q X hX hQ hx (half_pos hδ),
    ht.eventually (gt_mem_nhds (half_pos hδ))] with n hn he
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Interval.square_penalty (half_pos hε) (m n i) (S.initial μ i) (θ n i))
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hs
  unfold dual at hn ⊢
  unfold f at he
  linarith only [hn,he,hs]

end Start

end
end LSV.Calibration.V5
