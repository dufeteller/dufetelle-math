/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScoredCoupling
import LSV.Interval.FluxLimit

/-!
# Stability of all four nonlinear currents for the V5 bounds
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


def weightR (P : Potential d) (z : Cylinder) : ℝ := P.R (z.1.1,z.2)

theorem Bounds.moment_growth (B : Bounds P D) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ d.domain,
      |d.normalized w| ^ B.h ≤ C * P.R (w.1,w.2.2) := by
  obtain ⟨C,hC,h⟩ := B.normalized_powers B.one_lt B.lt_max
  refine ⟨C,hC,fun w hw => ?_⟩
  have hp : 0 < d.normalized w :=
    div_pos (d.V_pos _ hw.1 _ _ hw.2) (d.scale.positive _)
  rw [abs_of_pos hp]
  exact (le_add_of_nonneg_right (rpow_nonneg (inv_nonneg.mpr hp.le) _)).trans
    (h _ hw.1 _ _ hw.2)

structure DensityLimit (P : Potential d) (pn : ℕ → Cylinder → ℝ) (p : Cylinder → ℝ) : Prop where
  strong : Strong d.scalarModel.cylinder pn p
  positive : ∀ n, ∀ᵐ z ∂d.scalarModel.cylinder, 0 ≤ pn n z
  budget : ∃ K : ℝ, ∀ n, Integrable (fun z => weightR P z * pn n z) d.scalarModel.cylinder ∧
    (∫ z, weightR P z * pn n z ∂d.scalarModel.cylinder) ≤ K

variable {pn : ℕ → Cylinder → ℝ} {p : Cylinder → ℝ}

theorem DensityLimit.limit_nonnegative (H : DensityLimit P pn p) :
    ∀ᵐ z ∂d.scalarModel.cylinder, 0 ≤ p z := by
  obtain ⟨ns,_,hae⟩ := LSV.exists_subsequence_ae_of_L1 pn p
    H.strong.2.1 H.strong.1 H.strong.2.2
  filter_upwards [hae,ae_all_iff.mpr H.positive] with z hz h
  exact ge_of_tendsto hz (Eventually.of_forall (fun n => h (ns n)))

theorem DensityLimit.multiplier (H : DensityLimit P pn p) (B : Bounds P D)
    (c : Point → ℝ) (hc : Measurable c) {L : ℝ} (hL : 0 < L)
    (he : ∀ w ∈ d.domain, |c w| ^ B.h ≤ L * P.R (w.1,w.2.2)) :
    Strong d.scalarModel.cylinder (fun n z => c (point z) * pn n z) (fun z => c (point z) * p z) := by
  obtain ⟨K,hK⟩ := H.budget
  have hmc : AEStronglyMeasurable (c ∘ point) d.scalarModel.cylinder := (hc.comp measurable_point).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ z ∂d.scalarModel.cylinder, |c (point z)|^B.h * pn n z ≤
      L * (weightR P z * pn n z) := by
    filter_upwards [d.scalarModel.ae_domain, H.positive n] with z hz hp
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he _ hz) hp
  have hi (n : ℕ) : Integrable (fun z => |c (point z)|^B.h * pn n z) d.scalarModel.cylinder := by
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

namespace Data
variable (d : Data)

def marginal (p : Cylinder → ℝ) (w : ℝ × ℝ) : ℝ := ∫ y, p (w,y) ∂d.scalarModel.factor

def calibrated (p : Cylinder → ℝ) : Cylinder → ℝ :=
  Calibration.flux (ν := d.scalarModel.factor) p (d.normalized ∘ point) (d.marginal p)

def priceFlux (p : Cylinder → ℝ) (z : Cylinder) : ℝ := d.a z.1 * d.calibrated p z
def driftFlux (p : Cylinder → ℝ) (z : Cylinder) : ℝ := d.b (point z) * p z
def factorFlux (p : Cylinder → ℝ) (z : Cylinder) : ℝ := d.eta (point z)^2 * p z
def mixedFlux (p : Cylinder → ℝ) (z : Cylinder) : ℝ :=
  d.rho (point z) * (Real.sqrt (d.priceFlux p z) * Real.sqrt (d.factorFlux p z))

theorem ae_variance_positive : ∀ᵐ z ∂d.scalarModel.cylinder, 0 < (d.normalized ∘ point) z :=
  d.scalarModel.ae_domain.mono fun _ hz => div_pos (d.V_pos _ hz.1 _ _ hz.2) (d.scale.positive _)

theorem calibrated_mass (hi : Integrable p d.scalarModel.cylinder) (hp : ∀ᵐ z ∂d.scalarModel.cylinder, 0 ≤ p z)
    (hV : Integrable (fun z => d.normalized (point z) * p z) d.scalarModel.cylinder) :
    Integrable (d.calibrated p) d.scalarModel.cylinder ∧
    d.marginal (d.calibrated p) =ᵐ[d.scalarModel.base] d.marginal p ∧
    (∀ᵐ z ∂d.scalarModel.cylinder, 0 ≤ d.calibrated p z) ∧
    (∫ z, d.calibrated p z ∂d.scalarModel.cylinder) = ∫ z, p z ∂d.scalarModel.cylinder :=
  Calibration.integrable_flux_nonnegative_marginal p (d.normalized ∘ point) (d.marginal p) hi hp
    (d.ae_variance_positive.mono fun _ hv _ => hv) hV (Filter.EventuallyEq.rfl)

theorem mixed_eq {z : Cylinder} (hz : point z ∈ d.domain) (hp : 0 ≤ p z)
    (A : ℝ) (hA : 0 ≤ A) (he : d.priceFlux p z = A * p z) :
    d.mixedFlux p z = d.rho (point z) * d.eta (point z) * Real.sqrt A * p z := by
  have he' : 0 < d.eta (point z) := d.eta_pos _ hz.1 _ _ hz.2
  rw [mixedFlux, he, factorFlux, Real.sqrt_mul hA, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq he'.le]
  linear_combination d.rho (point z) * d.eta (point z) * Real.sqrt A * Real.sq_sqrt hp

end Data

theorem DensityLimit.calibrated (H : DensityLimit P pn p) (B : Bounds P D) :
    Strong d.scalarModel.cylinder (fun n => d.calibrated (pn n)) (d.calibrated p) ∧
    d.marginal (d.calibrated p) =ᵐ[d.scalarModel.base] d.marginal p ∧
    (∀ᵐ z ∂d.scalarModel.cylinder, 0 ≤ d.calibrated p z) ∧
    (∀ n, ∀ᵐ z ∂d.scalarModel.cylinder, 0 ≤ d.calibrated (pn n) z) ∧
    Integrable (fun z => d.normalized (point z) * p z) d.scalarModel.cylinder := by
  obtain ⟨K,hK,he⟩ := B.moment_growth
  have h := H.multiplier B d.normalized d.measurable_normalized hK he
  have hi := d.calibrated_mass H.strong.1 H.limit_nonnegative h.1
  have hin (n : ℕ) := d.calibrated_mass (H.strong.2.1 n) (H.positive n) (h.2.1 n)
  refine ⟨⟨hi.1,fun n => (hin n).1,?_⟩,hi.2.1,hi.2.2.1,fun n => (hin n).2.2.1,h.1⟩
  exact Calibration.flux_L1_tendsto_nonnegative_marginal pn (fun _ => d.normalized ∘ point)
    p (d.normalized ∘ point) (fun n => d.marginal (pn n)) (d.marginal p)
    H.strong.2.1 H.strong.1 H.positive H.limit_nonnegative
    (fun _ => d.ae_variance_positive.mono fun _ hz _ => hz)
    (d.ae_variance_positive.mono fun _ hz _ => hz)
    h.2.1 h.1 (fun _ => Filter.EventuallyEq.rfl) Filter.EventuallyEq.rfl H.strong.2.2 h.2.2

/-- All four terms of the generator converge along the very same sequence.
The price drift is minus one half of the first flux. -/
theorem DensityLimit.generator_fluxes (H : DensityLimit P pn p) (B : Bounds P D)
    (A : Target d) :
    Strong d.scalarModel.cylinder (fun n => d.priceFlux (pn n)) (d.priceFlux p) ∧
    Strong d.scalarModel.cylinder (fun n => d.driftFlux (pn n)) (d.driftFlux p) ∧
    Strong d.scalarModel.cylinder (fun n => d.factorFlux (pn n)) (d.factorFlux p) ∧
    Strong d.scalarModel.cylinder (fun n => d.mixedFlux (pn n)) (d.mixedFlux p) := by
  obtain ⟨hc,_,hc0,hcn0,_⟩ := H.calibrated B
  have ha (z : Cylinder) (hz : point z ∈ d.domain) : 0 < d.a z.1 :=
    A.amin_pos.trans_le (A.bounds _ hz.1 _).1
  have ha' : ∀ᵐ z ∂d.scalarModel.cylinder, |d.a z.1| ≤ A.amax := by
    filter_upwards [d.scalarModel.ae_domain] with z hz
    rw [abs_of_pos (ha z hz)]
    exact (A.bounds _ hz.1 _).2
  have hx : Strong d.scalarModel.cylinder (fun n => d.priceFlux (pn n)) (d.priceFlux p) :=
    hc.bounded (fun z => d.a z.1) (d.ma.comp measurable_fst) ha'
  have hg (w : Point) (hw : w ∈ d.domain) :
      (|d.b w| + d.eta w^2)^B.h ≤ (2*B.C)*P.R (w.1,w.2.2) :=
    (B.growth _ hw _ hw.2).trans_eq (by ring)
  have hC : 0 < 2*B.C := mul_pos (by norm_num) B.positive
  have hb : Strong d.scalarModel.cylinder (fun n => d.driftFlux (pn n)) (d.driftFlux p) :=
    H.multiplier B d.b d.mb hC (fun w hw =>
      (Real.rpow_le_rpow (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
        (zero_le_one.trans B.one_lt.le)).trans (hg w hw))
  have hy : Strong d.scalarModel.cylinder (fun n => d.factorFlux (pn n)) (d.factorFlux p) := by
    refine H.multiplier B (fun w => d.eta w^2) (d.meta'.pow_const 2) hC ?_
    intro w hw
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left (abs_nonneg _))
      (zero_le_one.trans B.one_lt.le)).trans (hg w hw)
  refine ⟨hx,hb,hy,?_⟩
  have hxy : Strong d.scalarModel.cylinder
      (fun n z => Real.sqrt (d.priceFlux (pn n) z) * Real.sqrt (d.factorFlux (pn n) z))
      (fun z => Real.sqrt (d.priceFlux p z) * Real.sqrt (d.factorFlux p z)) := by
    refine LSV.sqrt_product_L1_tendsto _ _ _ _ hx.2.1 hy.2.1 hx.1 hy.1
      (fun n => ?_) (fun n => ?_) ?_ ?_ hx.2.2 hy.2.2
    · exact (d.scalarModel.ae_domain.and (hcn0 n)).mono fun z hz => mul_nonneg (ha z hz.1).le hz.2
    · exact (H.positive n).mono fun _ hz => mul_nonneg (sq_nonneg _) hz
    · exact (d.scalarModel.ae_domain.and hc0).mono fun z hz => mul_nonneg (ha z hz.1).le hz.2
    · exact H.limit_nonnegative.mono fun _ hz => mul_nonneg (sq_nonneg _) hz
  exact hxy.bounded (d.rho ∘ point) (d.mrho.comp measurable_point) (K := 1)
    (d.scalarModel.ae_domain.mono fun _ hz => (d.correlation _ hz.1 _ _ hz.2).le)

end
end LSV.Calibration.V5
