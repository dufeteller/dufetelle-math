/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TrueKernels

/-!
# Preserving a weighted cost bound under convex combinations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic hiding kernel
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

open Fisher (kernel kernel_smooth kernel_compact kernel_support kernel_mass kernel_integrable)

open LSV.Interval (PriceDensity SectionDerivative)
open Fisher (smoothed times plane Section convolution_integrable)
variable {D : V5.Data} (H : V5.Target D) (P : PriceDensity D.T Q) (hQ : PriceEquation D.a D.T Q)

open Flux (radius radius_pos radius_le radius_limit)
open V5 (scoreCost measurable_scoreCost)
variable {n j : ℕ} {τ : ℝ}


def bandCost (τ p : ℝ) (q g : Field) :=
  ∫⁻ t in Ioc τ (2*τ), payment q g p t

def blend (b : ℝ) (f g : Field) : Field := fun z => (1-b)*f z + b*g z

theorem convex_power (hp : 1 ≤ p) (hb : b ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    |(1-b)*x+b*y|^p ≤ (1-b)*|x|^p+b*|y|^p := by
  have ha := sub_nonneg.mpr hb.2
  have hh := abs_add_le ((1-b)*x) (b*y)
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb.1] at hh
  refine (rpow_le_rpow (abs_nonneg _) hh (zero_le_one.trans hp)).trans ?_
  exact (convexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg x)) (mem_Ici.mpr (abs_nonneg y))
    ha hb.1 (sub_add_cancel ..)

theorem convex_cost {g : Field} (hp : 1 ≤ p) (hb : b ∈ Icc (0:ℝ) 1) (hq : 0 ≤ q z) :
    scoreCost p q (blend b f g) z ≤ ENNReal.ofReal (1-b) * scoreCost p q f z +
      ENNReal.ofReal b * scoreCost p q g z := by
  have h₁ := sub_nonneg.mpr hb.2
  have h₂ := hb.1
  unfold scoreCost blend
  rw [← ENNReal.ofReal_mul h₁,← ENNReal.ofReal_mul h₂,← ENNReal.ofReal_add (by positivity)
    (by positivity),← mul_div_assoc,← mul_div_assoc,← add_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (convex_power hp hb _ _) (by positivity))

theorem convex_budget {g : Field} (hp : 1 ≤ p) (hb : b ∈ Icc (0:ℝ) 1)
    (hq : Measurable q) (hf : Measurable f) (hg : Measurable g)
    (hh : ∀ t ∈ Ioc τ (2*τ), ∀ x, 0 ≤ q (t,x))
    {A : ℝ≥0∞} (h₁ : bandCost τ p q f ≤ A) (h₂ : bandCost τ p q g ≤ A) :
    bandCost τ p q (blend b f g) ≤ A := by
  have hm : Measurable (scoreCost p q f) := measurable_scoreCost hq hf
  have hx : Measurable (scoreCost p q g) := measurable_scoreCost hq hg
  have hi (t : ℝ) (ht : t ∈ Ioc τ (2*τ)) : payment q (blend b f g) p t ≤
      ENNReal.ofReal (1-b)*payment q f p t + ENNReal.ofReal b*payment q g p t := by
    unfold payment
    have mf : Measurable (fun x => scoreCost p q f (t,x)) := hm.comp (measurable_const.prodMk measurable_id)
    have mg : Measurable (fun x => scoreCost p q g (t,x)) := hx.comp (measurable_const.prodMk measurable_id)
    erw [← lintegral_const_mul _ mf,
      ← lintegral_const_mul _ mg,
      ← lintegral_add_left (measurable_const.mul mf)]
    exact lintegral_mono fun x => convex_cost hp hb (hh t ht x)
  have hm' : Measurable (payment q f p) := hm.lintegral_prod_right'
  have hx' : Measurable (payment q g p) := hx.lintegral_prod_right'
  have hu := lintegral_mono_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono hi)
  erw [lintegral_add_left (measurable_const.mul hm'),lintegral_const_mul _ hm',
    lintegral_const_mul _ hx'] at hu
  refine hu.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ bot_le) (mul_le_mul_of_nonneg_left h₂ bot_le)).trans_eq ?_)
  rw [← add_mul,← ENNReal.ofReal_add (sub_nonneg.mpr hb.2) hb.1,sub_add_cancel,
    ENNReal.ofReal_one,one_mul]

end Morrey

end
end LSV.Calibration.CIR
