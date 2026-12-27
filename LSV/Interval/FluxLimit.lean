/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Model
import Foundations.MeasureTheory.CalibratedFluxConvergence
import Foundations.MeasureTheory.StrongWeightedProducts
import Foundations.MeasureTheory.MixedDensityConvergence

/-!
# All generator fluxes on the physical cylinder

The sole weighted bound on approximating densities is the integral of R.
The nonlinear flux uses exact fibre mass, and the mixed term is the
geometric mean of the two diagonal fluxes times the correlation. In
particular no convergence or lower bound for a conditional mean is supplied.
-/

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}

theorem Potential.anchor_bound (P : Potential d) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc 0 d.T, P.R (t,d.anchor) ≤ K := by
  obtain ⟨A,hA,h⟩ := P.envelope 1 zero_lt_one
  have hc : ContinuousOn (fun t => P.U (t,d.anchor)) (Icc 0 d.T) :=
    (P.continuous P.U (by simp)).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,d.anchor_mem⟩)
  obtain ⟨t₀,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr d.T_pos.le) hc
  refine ⟨A * Real.exp (P.U (t₀,d.anchor)), by positivity, ?_⟩
  intro t ht
  have hh := h t ht d.anchor d.anchor_mem
  rw [one_mul] at hh
  have hh' : P.R (t,d.anchor) ≤ A * Real.exp (P.U (t,d.anchor)) := by
    linarith [abs_nonneg (P.Ut (t,d.anchor)), abs_nonneg (P.Uy (t,d.anchor)),
      abs_nonneg (P.Uyy (t,d.anchor))]
  exact hh'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hmax ht)) hA.le)

theorem Bounds.variance_growth (B : Bounds P D) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ d.domain, |d.V z| ^ B.h ≤ K * P.R (z.1,z.2.2) := by
  obtain ⟨C,hC,h⟩ := B.powers B.h B.one_lt B.lt_max
  obtain ⟨M,hM,hm⟩ := P.anchor_bound
  obtain ⟨L,hL,hl⟩ := d.normalized
  have hL' := Real.rpow_pos_of_pos hL B.h
  refine ⟨C*(1+M)*L^B.h, by positivity, ?_⟩
  rintro ⟨t,x,y⟩ ⟨ht,hy⟩
  have hv := d.V_pos t ht x y hy
  have ha := d.V_pos t ht x d.anchor d.anchor_mem
  have hR : 1 ≤ P.R (t,y) := (P.one_le ht hy).trans (P.upper t ht y hy)
  have he := h t ht x y hy d.anchor d.anchor_mem
  have hq : (d.V (t,x,y) / d.V (t,x,d.anchor))^B.h ≤ C * ((1+M)*P.R (t,y)) := by
    refine le_trans ((le_add_of_nonneg_left (Real.rpow_nonneg
      (d.eta_pos t ht x y hy).le (-2*B.h))).trans he) ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    nlinarith [hm t ht]
  have hr := Real.rpow_le_rpow ha.le (hl t ht x).1 (zero_le_one.trans B.one_lt.le)
  rw [Real.div_rpow hv.le ha.le, div_le_iff₀ (Real.rpow_pos_of_pos ha B.h)] at hq
  change |d.V (t,x,y)| ^ B.h ≤ _ * P.R (t,y)
  rw [abs_of_pos hv]
  have hh := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ C * ((1+M)*P.R (t,y)) from by have := P.R_pos ht hy; positivity)
  exact (hq.trans hh).trans_eq (by ring)

/-- Reassociate the variables for integration over the factor at fixed (t,x). -/
abbrev Cylinder := (ℝ × ℝ) × ℝ

def point (z : Cylinder) : Point := (z.1.1,z.1.2,z.2)

theorem measurable_point : Measurable point :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

def weightR (P : Potential d) (z : Cylinder) : ℝ := P.R (z.1.1,z.2)

def Model.base (d : Model) : Measure (ℝ × ℝ) := volume.restrict (Icc 0 d.T ×ˢ univ)
def Model.factor (d : Model) : Measure ℝ := volume.restrict d.I

instance (d : Model) : SigmaFinite d.base := by unfold Model.base; infer_instance
instance (d : Model) : SigmaFinite d.factor := by unfold Model.factor; infer_instance

abbrev Model.cylinder (d : Model) := d.base.prod d.factor

theorem Model.ae_domain (d : Model) : ∀ᵐ z ∂d.cylinder, point z ∈ d.domain := by
  have ht : ∀ᵐ w ∂d.base, w ∈ Icc (0 : ℝ) d.T ×ˢ (univ : Set ℝ) :=
    ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)
  have hy : ∀ᵐ y ∂d.factor, y ∈ d.I := ae_restrict_mem d.isOpen.measurableSet
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae hy] with z h h'
  exact ⟨h.1,h'⟩

/-- All integrals in a strong convergence statement are genuine. -/
def Strong (m : Measure Cylinder) (fn : ℕ → Cylinder → ℝ) (f : Cylinder → ℝ) : Prop :=
  Integrable f m ∧ (∀ n, Integrable (fn n) m) ∧
  Tendsto (fun n => ∫ z, |fn n z - f z| ∂m) atTop (𝓝 0)

structure DensityLimit (P : Potential d) (pn : ℕ → Cylinder → ℝ) (p : Cylinder → ℝ) : Prop where
  strong : Strong d.cylinder pn p
  positive : ∀ n, ∀ᵐ z ∂d.cylinder, 0 ≤ pn n z
  budget : ∃ K : ℝ, ∀ n, Integrable (fun z => weightR P z * pn n z) d.cylinder ∧
    (∫ z, weightR P z * pn n z ∂d.cylinder) ≤ K

variable {pn : ℕ → Cylinder → ℝ} {p : Cylinder → ℝ}

theorem DensityLimit.limit_nonnegative (H : DensityLimit P pn p) :
    ∀ᵐ z ∂d.cylinder, 0 ≤ p z := by
  obtain ⟨ns,_,hae⟩ := LSV.exists_subsequence_ae_of_L1 pn p
    H.strong.2.1 H.strong.1 H.strong.2.2
  filter_upwards [hae,ae_all_iff.mpr H.positive] with z hz h
  exact ge_of_tendsto hz (Eventually.of_forall (fun n => h (ns n)))

theorem DensityLimit.multiplier (H : DensityLimit P pn p) (B : Bounds P D)
    (c : Point → ℝ) (hc : Measurable c) {L : ℝ} (hL : 0 < L)
    (he : ∀ w ∈ d.domain, |c w| ^ B.h ≤ L * P.R (w.1,w.2.2)) :
    Strong d.cylinder (fun n z => c (point z) * pn n z) (fun z => c (point z) * p z) := by
  obtain ⟨K,hK⟩ := H.budget
  have hmc : AEStronglyMeasurable (c ∘ point) d.cylinder := (hc.comp measurable_point).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ z ∂d.cylinder, |c (point z)|^B.h * pn n z ≤
      L * (weightR P z * pn n z) := by
    filter_upwards [d.ae_domain, H.positive n] with z hz hp
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he _ hz) hp
  have hi (n : ℕ) : Integrable (fun z => |c (point z)|^B.h * pn n z) d.cylinder := by
    have hm := (((continuous_abs.measurable.comp (hc.comp measurable_point)).pow_const B.h).aestronglyMeasurable).mul
      (H.strong.2.1 n).aestronglyMeasurable
    apply ((hK n).1.const_mul L).mono' hm
    filter_upwards [hb n, H.positive n] with z hz hp
    change ‖|c (point z)|^B.h * pn n z‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hp)]
    exact hz
  refine LSV.weighted_products_from_strong_L1 pn (fun _ z => c (point z)) p
    (fun z => c (point z)) B.h (L*K) B.one_lt H.strong.2.1 H.strong.1
    (fun _ => hmc) hmc H.positive (ae_of_all _ fun _ => tendsto_const_nhds) hi ?_ H.strong.2.2
  intro n
  have hh := integral_mono_ae (hi n) ((hK n).1.const_mul L) (hb n)
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hK n).2 hL.le)

theorem Strong.bounded {m : Measure Cylinder} (H : Strong m pn p)
    (c : Cylinder → ℝ) (hc : Measurable c) {K : ℝ} (hb : ∀ᵐ z ∂m, |c z| ≤ K) :
    Strong m (fun n z => c z * pn n z) (fun z => c z * p z) := by
  have h := LSV.bounded_multiplier_L1_of_ae_bound pn (fun _ => c) p c K H.2.1 H.1
    (fun _ => hc.aestronglyMeasurable) hc.aestronglyMeasurable
    (fun _ => hb) (ae_of_all _ fun _ => tendsto_const_nhds) H.2.2
  exact ⟨h.1,fun n => (H.2.1 n).bdd_mul hc.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb),h.2⟩

namespace Model
variable (d : Model)

def marginal (p : Cylinder → ℝ) (w : ℝ × ℝ) : ℝ := ∫ y, p (w,y) ∂d.factor

def calibrated (p : Cylinder → ℝ) : Cylinder → ℝ :=
  Calibration.flux (ν := d.factor) p (d.V ∘ point) (d.marginal p)

def priceFlux (p : Cylinder → ℝ) (z : Cylinder) : ℝ := d.a z.1 * d.calibrated p z
def driftFlux (p : Cylinder → ℝ) (z : Cylinder) : ℝ := d.b (point z) * p z
def factorFlux (p : Cylinder → ℝ) (z : Cylinder) : ℝ := d.eta (point z)^2 * p z
def mixedFlux (p : Cylinder → ℝ) (z : Cylinder) : ℝ :=
  d.rho (point z) * (Real.sqrt (d.priceFlux p z) * Real.sqrt (d.factorFlux p z))

theorem ae_variance_positive : ∀ᵐ z ∂d.cylinder, 0 < (d.V ∘ point) z :=
  d.ae_domain.mono fun _ hz => d.V_pos _ hz.1 _ _ hz.2

theorem calibrated_mass (hi : Integrable p d.cylinder) (hp : ∀ᵐ z ∂d.cylinder, 0 ≤ p z)
    (hV : Integrable (fun z => d.V (point z) * p z) d.cylinder) :
    Integrable (d.calibrated p) d.cylinder ∧
    d.marginal (d.calibrated p) =ᵐ[d.base] d.marginal p ∧
    (∀ᵐ z ∂d.cylinder, 0 ≤ d.calibrated p z) ∧
    (∫ z, d.calibrated p z ∂d.cylinder) = ∫ z, p z ∂d.cylinder :=
  Calibration.integrable_flux_nonnegative_marginal p (d.V ∘ point) (d.marginal p) hi hp
    (d.ae_variance_positive.mono fun _ hv _ => hv) hV (Filter.EventuallyEq.rfl)

theorem mixed_eq {z : Cylinder} (hz : point z ∈ d.domain) (hp : 0 ≤ p z)
    (A : ℝ) (hA : 0 ≤ A) (he : d.priceFlux p z = A * p z) :
    d.mixedFlux p z = d.rho (point z) * d.eta (point z) * Real.sqrt A * p z := by
  have he' : 0 < d.eta (point z) := d.eta_pos _ hz.1 _ _ hz.2
  rw [mixedFlux, he, factorFlux, Real.sqrt_mul hA, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq he'.le]
  linear_combination d.rho (point z) * d.eta (point z) * Real.sqrt A * Real.sq_sqrt hp

end Model

theorem DensityLimit.calibrated (H : DensityLimit P pn p) (B : Bounds P D) :
    Strong d.cylinder (fun n => d.calibrated (pn n)) (d.calibrated p) ∧
    d.marginal (d.calibrated p) =ᵐ[d.base] d.marginal p ∧
    (∀ᵐ z ∂d.cylinder, 0 ≤ d.calibrated p z) ∧
    (∀ n, ∀ᵐ z ∂d.cylinder, 0 ≤ d.calibrated (pn n) z) ∧
    Integrable (fun z => d.V (point z) * p z) d.cylinder := by
  obtain ⟨K,hK,he⟩ := B.variance_growth
  have h := H.multiplier B d.V d.mV hK he
  have hi := d.calibrated_mass H.strong.1 H.limit_nonnegative h.1
  have hin (n : ℕ) := d.calibrated_mass (H.strong.2.1 n) (H.positive n) (h.2.1 n)
  refine ⟨⟨hi.1,fun n => (hin n).1,?_⟩,hi.2.1,hi.2.2.1,fun n => (hin n).2.2.1,h.1⟩
  exact Calibration.flux_L1_tendsto_nonnegative_marginal pn (fun _ => d.V ∘ point)
    p (d.V ∘ point) (fun n => d.marginal (pn n)) (d.marginal p)
    H.strong.2.1 H.strong.1 H.positive H.limit_nonnegative
    (fun _ => d.ae_variance_positive.mono fun _ hz _ => hz)
    (d.ae_variance_positive.mono fun _ hz _ => hz)
    h.2.1 h.1 (fun _ => Filter.EventuallyEq.rfl) Filter.EventuallyEq.rfl H.strong.2.2 h.2.2

/-- All four terms of the generator converge along the very same sequence.
The price drift is minus one half of the first flux. -/
theorem DensityLimit.generator_fluxes (H : DensityLimit P pn p) (B : Bounds P D)
    (A : Target d) :
    Strong d.cylinder (fun n => d.priceFlux (pn n)) (d.priceFlux p) ∧
    Strong d.cylinder (fun n => d.driftFlux (pn n)) (d.driftFlux p) ∧
    Strong d.cylinder (fun n => d.factorFlux (pn n)) (d.factorFlux p) ∧
    Strong d.cylinder (fun n => d.mixedFlux (pn n)) (d.mixedFlux p) := by
  obtain ⟨hc,_,hc0,hcn0,_⟩ := H.calibrated B
  have ha (z : Cylinder) (hz : point z ∈ d.domain) : 0 < d.a z.1 :=
    A.amin_pos.trans_le (A.bounds _ hz.1 _).1
  have ha' : ∀ᵐ z ∂d.cylinder, |d.a z.1| ≤ A.amax := by
    filter_upwards [d.ae_domain] with z hz
    rw [abs_of_pos (ha z hz)]
    exact (A.bounds _ hz.1 _).2
  have hx : Strong d.cylinder (fun n => d.priceFlux (pn n)) (d.priceFlux p) :=
    hc.bounded (fun z => d.a z.1) (d.ma.comp measurable_fst) ha'
  have hg (w : Point) (hw : w ∈ d.domain) :
      (|d.b w| + d.eta w^2)^B.h ≤ (2*B.C)*P.R (w.1,w.2.2) :=
    (B.growth _ hw.1 _ _ hw.2 _ hw.2).trans_eq (by ring)
  have hC : 0 < 2*B.C := mul_pos (by norm_num) B.positive
  have hb : Strong d.cylinder (fun n => d.driftFlux (pn n)) (d.driftFlux p) :=
    H.multiplier B d.b d.mb hC (fun w hw =>
      (Real.rpow_le_rpow (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
        (zero_le_one.trans B.one_lt.le)).trans (hg w hw))
  have hy : Strong d.cylinder (fun n => d.factorFlux (pn n)) (d.factorFlux p) := by
    refine H.multiplier B (fun w => d.eta w^2) (d.meta'.pow_const 2) hC ?_
    intro w hw
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left (abs_nonneg _))
      (zero_le_one.trans B.one_lt.le)).trans (hg w hw)
  refine ⟨hx,hb,hy,?_⟩
  have hxy : Strong d.cylinder
      (fun n z => Real.sqrt (d.priceFlux (pn n) z) * Real.sqrt (d.factorFlux (pn n) z))
      (fun z => Real.sqrt (d.priceFlux p z) * Real.sqrt (d.factorFlux p z)) := by
    refine LSV.sqrt_product_L1_tendsto _ _ _ _ hx.2.1 hy.2.1 hx.1 hy.1
      (fun n => ?_) (fun n => ?_) ?_ ?_ hx.2.2 hy.2.2
    · exact (d.ae_domain.and (hcn0 n)).mono fun z hz => mul_nonneg (ha z hz.1).le hz.2
    · exact (H.positive n).mono fun _ hz => mul_nonneg (sq_nonneg _) hz
    · exact (d.ae_domain.and hc0).mono fun z hz => mul_nonneg (ha z hz.1).le hz.2
    · exact H.limit_nonnegative.mono fun _ hz => mul_nonneg (sq_nonneg _) hz
  exact hxy.bounded (d.rho ∘ point) (d.mrho.comp measurable_point) (K := d.rhoStar)
    (d.ae_domain.mono fun _ hz => d.correlation _ hz.1 _ _ hz.2)

end
end LSV.Interval
