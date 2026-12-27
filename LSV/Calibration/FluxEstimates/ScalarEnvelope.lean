/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarWeakBridge
import LSV.WeakTorusEntropyFibres

open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace LSV.FluxEstimates
noncomputable section

-- Use an existing representative with increments on arbitrary bounded
-- intervals. No new AC/FTC development is necessary for the envelope.
theorem interval_representative_oscillation (u D : ℝ → ℝ) (l r : ℝ)
    (hlr : l<r) (hu : Integrable u volume) (hD : Integrable D volume)
    (hw : LSV.HasWeakScalarDerivative u D) :
    ∃ H : ℝ → ℝ, u =ᵐ[volume.restrict (Ioo l r)] H ∧
      ∀ x∈Ioo l r, ∀ y∈Ioo l r, H x ≤ H y+∫ t, |D t| := by
  obtain ⟨H,he,hinc⟩ := LSV.weak_interval_representative_increments u D l r hlr
    hu.integrableOn hD.integrableOn (fun φ _ => (hw.2.2 φ).symm)
  have hb (s t : ℝ) (hst : s≤t) : |∫ z in s..t,D z| ≤ ∫ z, |D z| := by
    rw [intervalIntegral.integral_of_le hst]
    have hh : |∫ z in Ioc s t,D z| ≤ ∫ z in Ioc s t,|D z| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioc s t)) D)
    exact hh.trans (setIntegral_le_integral hD.abs (ae_of_all _ (fun _ => abs_nonneg _)))
  refine ⟨H,he,?_⟩
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · have hh := hinc x hx y hy hxy
    have hb' := hb x y hxy
    linarith [(abs_le.mp hb').1]
  · have hh := hinc y hy x hx hyx
    have hb' := hb y x hyx
    linarith [(abs_le.mp hb').2]

theorem scalar_interval_upper (u D : ℝ → ℝ) (l r : ℝ)
    (hlr : l<r) (hu : Integrable u volume) (hD : Integrable D volume)
    (hw : LSV.HasWeakScalarDerivative u D) :
    ∀ᵐ x ∂volume.restrict (Ioo l r),
      u x ≤ (∫ y, |u y|)/(r-l) + ∫ y, |D y| := by
  obtain ⟨H,he,hinc⟩ := interval_representative_oscillation u D l r hlr hu hD hw
  let ν := volume.restrict (Ioo l r)
  let C := ∫ y, |D y|
  let U := ∫ y, |u y|
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hm (c : ℝ) : (∫ _ : ℝ, c ∂ν) = (r-l)*c := by
    rw [integral_const]
    simp [ν,Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hlr.le)]
  filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with x hx hxm
  have hy : ∀ᵐ y ∂ν, u x ≤ |u y| +C := by
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with y hy hym
    have hh := hinc x hxm y hym
    rw [← hx,← hy] at hh
    linarith [le_abs_self (u y)]
  have hle := integral_mono_ae (integrable_const (u x))
    (hu.abs.integrableOn.add (integrable_const C)) hy
  change (∫ _ : ℝ, u x ∂ν) ≤ ∫ y, |u y| + C ∂ν at hle
  rw [hm, integral_add (show Integrable (fun y => |u y|) ν from hu.abs.integrableOn)
    (integrable_const C), hm] at hle
  have hU : (∫ y, |u y| ∂ν) ≤ U :=
    setIntegral_le_integral hu.abs (ae_of_all _ (fun _ => abs_nonneg _))
  have hdiv : 0 < r-l := sub_pos.mpr hlr
  have hfinal : u x-C ≤ U/(r-l) := by
    apply (le_div_iff₀ hdiv).2
    linarith [hle,hU]
  linarith

-- An exhaustion, with one countable exceptional set; no measurable choice
-- of a global continuous representative is required.
theorem scalar_upper_from_weak (u D : ℝ → ℝ) (hu : Integrable u volume)
    (hD : Integrable D volume) (hw : LSV.HasWeakScalarDerivative u D) :
    ∀ᵐ x ∂volume, u x ≤ ∫ y, |D y| := by
  let U := ∫ y, |u y|
  let C := ∫ y, |D y|
  have hN (n : ℕ) : ∀ᵐ x ∂volume,
      x ∈ Ioo (-(n:ℝ)-1) ((n:ℝ)+1) →
        u x ≤ U/(((n:ℝ)+1)-(-(n:ℝ)-1))+C := by
    apply (ae_restrict_iff' measurableSet_Ioo).mp
    exact scalar_interval_upper u D _ _ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hu hD hw
  filter_upwards [ae_all_iff.mpr hN] with x hx
  by_contra h
  have hgap : 0 < u x-C := sub_pos.mpr (lt_of_not_ge h)
  obtain ⟨n,hn⟩ := exists_nat_gt (max |x| (U/(u x-C)))
  have hnX := (le_max_left |x| (U/(u x-C))).trans_lt hn
  have hnU := (le_max_right |x| (U/(u x-C))).trans_lt hn
  have hmem : x ∈ Ioo (-(n:ℝ)-1) ((n:ℝ)+1) := by
    have hxabs := abs_lt.mp hnX
    constructor <;> linarith
  have hh := hx n hmem
  have hden : 0 < ((n:ℝ)+1)-(-(n:ℝ)-1) := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : U < (n:ℝ)*(u x-C) := by
    have h2 := (div_lt_iff₀ hgap).mp hnU
    simpa only [mul_comm] using h2
  have h2 : (u x-C)*(((n:ℝ)+1)-(-(n:ℝ)-1)) ≤ U :=
    (le_div_iff₀ hden).mp (by linarith [hh])
  nlinarith [mul_pos hgap (show 0 < (n:ℝ)+2 by positivity)]
end
end LSV.FluxEstimates
