/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LogBarrier
import LSV.Interval.ConditionalBounds
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Exponents, conditional centering and the derivative of the logarithmic barrier

The same pointwise inequality removes the diffusion weights in the interior
and controls the error of a cutoff at the boundary. All exponents refer to
one fixed potential.
-/

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}

theorem Bounds.allows_finite {b r : ℝ} (hb : B.betaMax = (b : WithTop ℝ)) :
    B.Allows r ↔ 1 < r ∧ r < 2*b/(1+b) := by
  have hh := B.lt_max
  rw [hb,WithTop.coe_lt_coe] at hh
  have hpos : 0 < 1+b := by linarith [B.one_lt]
  unfold Allows
  rw [hb,WithTop.coe_lt_coe]
  constructor
  · rintro ⟨hr,hr',he⟩
    rw [div_lt_iff₀ (by linarith : 0 < 2-r)] at he
    exact ⟨hr,(lt_div_iff₀ hpos).mpr (by nlinarith)⟩
  · rintro ⟨hr,he⟩
    have hr' : r < 2 := he.trans ((div_lt_iff₀ hpos).mpr (by linarith))
    rw [lt_div_iff₀ hpos] at he
    exact ⟨hr,hr',(div_lt_iff₀ (by linarith : 0 < 2-r)).mpr (by nlinarith)⟩

theorem Bounds.allows_infinite {r : ℝ} (hb : B.betaMax = ⊤) :
    B.Allows r ↔ 1 < r ∧ r < 2 := by simp [Bounds.Allows, hb]

theorem Bounds.Allows.one_lt_ratio {r : ℝ} (hr : B.Allows r) : 1 < r/(2-r) :=
  (lt_div_iff₀ (sub_pos.mpr hr.2.1)).mpr (by linarith [hr.1])

/-- An additive form of weighted Hölder. No loss at either endpoint is
incurred by using the elementary upper bound X + Y on X^a Y^(1-a). -/
theorem remove_weight {r w : ℝ} (hr : 1 < r) (hr' : r < 2) (hw : 0 < w) (g : ℝ) :
    |g| ^ r ≤ w * g^2 + w ^ (-(r/(2-r))) := by
  have ht : 0 ≤ r/2 := by linarith
  have hs : 0 ≤ 1-r/2 := by linarith
  have hc : -(r/(2-r)) * (1-r/2) = -(r/2) := by
    have : 0 < 2-r := sub_pos.mpr hr'
    field_simp
  have he : (w*g^2)^(r/2) * (w^(-(r/(2-r))))^(1-r/2) = |g|^r := by
    have hg : (g^2)^(r/2) = |g|^r := by
      rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
      ring_nf
    rw [Real.mul_rpow hw.le (sq_nonneg _), hg, ← Real.rpow_mul hw.le, hc,
      mul_right_comm, ← Real.rpow_add hw, add_neg_cancel, Real.rpow_zero, one_mul]
  have hx := mul_nonneg hw.le (sq_nonneg g)
  have hy := Real.rpow_nonneg hw.le (-(r/(2-r)))
  rw [← he]
  refine (mul_le_mul (Real.rpow_le_rpow hx (le_add_of_nonneg_right hy) ht)
    (Real.rpow_le_rpow hy (le_add_of_nonneg_left hx) hs)
    (Real.rpow_nonneg hy _) (Real.rpow_nonneg (add_nonneg hx hy) _)).trans_eq ?_
  rw [← Real.rpow_add_of_nonneg (add_nonneg hx hy) ht hs, add_sub_cancel, Real.rpow_one]

/-- Recovering the raw score from the tilted centered one costs a factor
two in L^r. The centering scalar can be the tilted mean. -/
theorem recenter_score {ν : Measure ℝ} [IsProbabilityMeasure ν] {r : ℝ}
    (hr : 1 < r) (f : ℝ → ℝ) (m : ℝ) (hi : Integrable f ν)
    (hf : (∫ y, f y ∂ν) = 0)
    (hH : Integrable (fun y => |f y - m| ^ r) ν) :
    (∀ y, f y = (f y - m) - ∫ z, (f z - m) ∂ν) ∧
    Integrable (fun y => |f y| ^ r) ν ∧
    (∫ y, |f y| ^ r ∂ν) ≤ 2 ^ r * (∫ y, |f y - m| ^ r ∂ν) := by
  have he : (∫ y, (f y - m) ∂ν) = -m := by
    rw [integral_sub hi (integrable_const m), hf, integral_const, probReal_univ, one_smul,
      zero_sub]
  refine ⟨fun y => by rw [he]; ring,?_⟩
  have hJ : |m| ^ r ≤ ∫ y, |f y - m| ^ r ∂ν := by
    have hh := norm_integral_le_integral_norm (μ := ν) (fun y => f y - m)
    simp only [Real.norm_eq_abs,he,abs_neg] at hh
    exact (Real.rpow_le_rpow (abs_nonneg _) hh (zero_le_one.trans hr.le)).trans
      (LSV.probability_mean_power_le (fun y => |f y-m|) r hr.le (ae_of_all _ fun _ =>
       abs_nonneg _) (hi.sub (integrable_const m)).abs hH)
  have hbound (y : ℝ) : |f y|^r ≤ 2^(r-1) * (|f y-m|^r + |m|^r) := by
    have hl : |f y| ≤ |f y-m| + |m| := by simpa using abs_add_le (f y-m) m
    apply (Real.rpow_le_rpow (abs_nonneg _) hl (zero_le_one.trans hr.le)).trans
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨|f y-m|,abs_nonneg _⟩ : NNReal) (⟨|m|,abs_nonneg _⟩ : NNReal) hr.le
  have hdom : Integrable (fun y => 2^(r-1) * (|f y-m|^r + |m|^r)) ν :=
    (hH.add (integrable_const _)).const_mul _
  have hid : Integrable (fun y => |f y|^r) ν := by
    apply hdom.mono' ((continuous_abs.rpow_const (fun _ => Or.inr
      (zero_le_one.trans hr.le))).comp_aestronglyMeasurable hi.aestronglyMeasurable)
    exact ae_of_all _ fun y => (Real.norm_of_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _)).le.trans (hbound y)
  refine ⟨hid,(integral_mono hid hdom hbound).trans ?_⟩
  rw [integral_const_mul, integral_add hH (integrable_const _), integral_const,
    probReal_univ, one_smul]
  have he' : (2 : ℝ)^r = 2^(r-1)*2 := by
    rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
  rw [he']
  nlinarith [mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ (2 : ℝ)^(r-1))]

/-- A direct consequence of (C) and the integrated logarithmic estimate.
There is no extra boundary assumption on the initial distribution. -/
theorem Bounds.barrier_gradient (B : Bounds P D) {r : ℝ} (hr : B.Allows r)
    {m : Measure Point} (hm : ∀ᵐ z ∂m, z ∈ d.domain)
    (hR : Integrable (fun z => P.R (Potential.ty z)) m)
    (he : Integrable P.energy m) :
    Integrable (fun z => |P.phiY (Potential.ty z)| ^ r) m := by
  obtain ⟨K,hK,h⟩ := B.powers _ hr.one_lt_ratio hr.2.2
  have mt : Measurable Potential.ty :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hy : Measurable (fun z => P.phiY (Potential.ty z)) :=
    (P.my.comp mt).div (P.mU.comp mt)
  apply (he.add (hR.const_mul (2*K))).mono'
    ((continuous_abs.measurable.comp hy).pow_const r).aestronglyMeasurable
  filter_upwards [hm] with z hz
  change ‖|P.phiY (Potential.ty z)| ^ r‖ ≤ P.energy z + 2*K * P.R (Potential.ty z)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hp : 0 < d.eta z := d.eta_pos _ hz.1 _ _ hz.2
  refine (remove_weight hr.1 hr.2.1 (pow_pos hp 2) _).trans ?_
  rw [Potential.energy, mul_pow, ← Real.rpow_two, ← Real.rpow_mul hp.le]
  have hh := h z.1 hz.1 z.2.1 z.2.2 hz.2 z.2.2 hz.2
  have hh' : (d.eta z)^(-2*(r/(2-r))) ≤ K*(P.R (Potential.ty z) + P.R (Potential.ty z)) :=
    (le_add_of_nonneg_right (Real.rpow_nonneg
      (div_pos (d.V_pos _ hz.1 _ _ hz.2) (d.V_pos _ hz.1 _ _ hz.2)).le _)).trans hh
  rw [mul_neg, ← neg_mul]
  linarith

end
end LSV.Interval
