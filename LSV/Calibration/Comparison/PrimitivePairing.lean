/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.Comparison.InitialTrace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rectangular primitives and local density comparison

Fubini's theorem pairs the primitive over the region `x ≤ a`, `y > b` with
a test over the transposed region `a ≥ x`, `b < y`. In the smooth compactly
supported case this corresponds to taking the negative mixed derivative
of the smoothing kernel. We use its integral representation directly.

The two finite laws may have singular parts outside the region on which
the kernel is supported. Only the values of the primitive on the support
of the mixed derivative enter the estimate.
-/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace LSV.Calibration.Comparison

noncomputable section

/-- Kernel reconstructed from the signed mixed derivative. -/
def rectangleLawTest (g : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ :=
  ∫ z in Ici w.1 ×ˢ Iio w.2, g z

/-- Lower price and upper factor primitive of a real density relative to `μ`. -/
def rectanglePrimitive (μ : Measure (ℝ × ℝ)) (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ w in Iic z.1 ×ˢ Ioi z.2, p w ∂μ

/-- The order of integration can be exchanged for every integrable signed
density. Both pairings are absolutely integrable. -/
theorem rectangle_fubini
    {μ : Measure (ℝ × ℝ)} [SFinite μ] {p g : ℝ × ℝ → ℝ}
    (hp : Integrable p μ) (hg : Integrable g) :
    Integrable (fun w => rectangleLawTest g w * p w) μ ∧
    Integrable (fun z => g z * rectanglePrimitive μ p z) ∧
    (∫ w, rectangleLawTest g w * p w ∂μ) = ∫ z, g z * rectanglePrimitive μ p z := by
  let B : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {u | u.2.1 ≤ u.1.1 ∧ u.1.2 < u.2.2}
  have hm : MeasurableSet B :=
    (measurableSet_le measurable_snd.fst measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.snd measurable_snd.snd)
  let V := B.indicator (fun u => g u.1 * p u.2)
  have hV : Integrable V (volume.prod μ) := (hg.mul_prod hp).indicator hm
  have hA (w : ℝ × ℝ) : (∫ z, V (z, w)) = rectangleLawTest g w * p w := by
    change (∫ z, (Ici w.1 ×ˢ Iio w.2).indicator (fun z => g z * p w) z) = _
    rw [integral_indicator (measurableSet_Ici.prod measurableSet_Iio), integral_mul_const]
    rfl
  have hB (z : ℝ × ℝ) : (∫ w, V (z, w) ∂μ) = g z * rectanglePrimitive μ p z := by
    change (∫ w, (Iic z.1 ×ˢ Ioi z.2).indicator (fun w => g z * p w) w ∂μ) = _
    rw [integral_indicator (measurableSet_Iic.prod measurableSet_Ioi), integral_const_mul]
    rfl
  refine ⟨hV.integral_prod_right.congr (ae_of_all _ hA),
    hV.integral_prod_left.congr (ae_of_all _ hB), ?_⟩
  calc
    _ = ∫ w, ∫ z, V (z, w) ∂volume ∂μ :=
      integral_congr_ae (ae_of_all _ fun w => (hA w).symm)
    _ = ∫ z, ∫ w, V (z, w) ∂μ :=
      (integral_prod_symm V hV).symm.trans (integral_prod V hV)
    _ = _ := integral_congr_ae (ae_of_all _ hB)

/-- The primitive of a law is a rectangle probability for a probability measure. -/
theorem rectangle_fubini_law
    {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {g : ℝ × ℝ → ℝ} (hg : Integrable g) :
    Integrable (rectangleLawTest g) μ ∧
    Integrable (fun z => g z * μ.real (Iic z.1 ×ˢ Ioi z.2)) ∧
    (∫ w, rectangleLawTest g w ∂μ) = ∫ z, g z * μ.real (Iic z.1 ×ˢ Ioi z.2) := by
  simpa [rectanglePrimitive, setIntegral_const] using
    rectangle_fubini (μ := μ) (integrable_const (1 : ℝ)) hg

/-- The difference of the two lower price and upper factor primitives. -/
def rectangleLawDifference (μ ν : Measure (ℝ × ℝ)) (z : ℝ × ℝ) : ℝ :=
  μ.real (Iic z.1 ×ˢ Ioi z.2) - ν.real (Iic z.1 ×ˢ Ioi z.2)

/-- Mixed derivative pairing for the difference of two arbitrary finite laws. -/
theorem integral_rectangleLawTest_sub
    {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : ℝ × ℝ → ℝ} (hg : Integrable g) :
    (∫ w, rectangleLawTest g w ∂μ) - (∫ w, rectangleLawTest g w ∂ν) =
      ∫ z, g z * rectangleLawDifference μ ν z := by
  obtain ⟨_, hi, hμ⟩ := rectangle_fubini_law (μ := μ) hg
  obtain ⟨_, hj, hν⟩ := rectangle_fubini_law (μ := ν) hg
  rw [hμ, hν, ← integral_sub hi hj]
  simp only [rectangleLawDifference, mul_sub]

/-- A density on a neighbourhood of the support of the test suffices to
transfer integrability and the integral to volume measure. -/
theorem integral_test_local_density
    {μ : Measure (ℝ × ℝ)} {S : Set (ℝ × ℝ)} {f k : ℝ × ℝ → ℝ}
    (hμ : μ.restrict S = (volume.restrict S).withDensity (fun z => ENNReal.ofReal (f z)))
    (hf : AEMeasurable f (volume.restrict S)) (hf₀ : 0 ≤ᵐ[volume.restrict S] f)
    (hk : Integrable k μ) (hs : ∀ z ∉ S, k z = 0) :
    Integrable (fun z => k z * f z) ∧ (∫ z, k z * f z) = ∫ z, k z ∂μ := by
  have ht : ∀ᵐ z ∂volume.restrict S, ENNReal.ofReal (f z) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun z => ENNReal.toReal (ENNReal.ofReal (f z)) • k z) =ᵐ[volume.restrict S]
      (fun z => k z * f z) := by
    filter_upwards [hf₀] with z hz
    rw [smul_eq_mul, ENNReal.toReal_ofReal hz, mul_comm]
  have hi : Integrable k (μ.restrict S) := hk.integrableOn
  rw [hμ] at hi
  have hi' : IntegrableOn (fun z => k z * f z) S volume :=
    ((integrable_withDensity_iff_integrable_smul₀' hf.ennreal_ofReal ht).mp hi).congr he
  have hs' : ∀ z ∉ S, k z * f z = 0 := fun z hz => by rw [hs z hz, zero_mul]
  refine ⟨hi'.integrable_of_forall_notMem_eq_zero hs', ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs',
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hs, hμ,
    integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal ht]
  exact integral_congr_ae he.symm

/-- Only local densities and almost everywhere agreement of the chosen
primitive with the rectangle masses on the support of `g` are needed. -/
theorem rectangle_pairing_local_densities
    {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set (ℝ × ℝ)} {f₁ f₂ k g U : ℝ × ℝ → ℝ}
    (hμ : μ.restrict S = (volume.restrict S).withDensity (fun z => ENNReal.ofReal (f₁ z)))
    (hν : ν.restrict S = (volume.restrict S).withDensity (fun z => ENNReal.ofReal (f₂ z)))
    (hf₁ : AEMeasurable f₁ (volume.restrict S)) (hf₁₀ : 0 ≤ᵐ[volume.restrict S] f₁)
    (hf₂ : AEMeasurable f₂ (volume.restrict S)) (hf₂₀ : 0 ≤ᵐ[volume.restrict S] f₂)
    (hs : ∀ z ∉ S, k z = 0) (hg : Integrable g)
    (hkg : ∀ w, k w = rectangleLawTest g w)
    (hU : ∀ᵐ z ∂volume, g z ≠ 0 → U z = rectangleLawDifference μ ν z) :
    Integrable (fun w => k w * (f₁ w - f₂ w)) ∧
    (∫ w, k w * (f₁ w - f₂ w)) = ∫ z, g z * U z := by
  have hm : Integrable k μ := by
    rw [funext hkg]
    exact (rectangle_fubini_law hg).1
  have hn : Integrable k ν := by
    rw [funext hkg]
    exact (rectangle_fubini_law hg).1
  obtain ⟨hi, h₁⟩ := integral_test_local_density hμ hf₁ hf₁₀ hm hs
  obtain ⟨hj, h₂⟩ := integral_test_local_density hν hf₂ hf₂₀ hn hs
  simp only [mul_sub]
  refine ⟨hi.sub hj, ?_⟩
  rw [integral_sub hi hj, h₁, h₂, funext hkg, integral_rectangleLawTest_sub hg]
  apply integral_congr_ae
  filter_upwards [hU] with z hz
  by_cases h : g z = 0
  · simp [h]
  · rw [hz h]

/-- Exponential pointwise comparison for the difference of two densities
defined locally. The mixed derivative representation of the kernel and
local agreement of the primitive imply the smoothing identity by Fubini.
No absolute continuity outside `S` or square integrability of the global
rectangle mass difference is required. -/
theorem local_density_le_exp_of_rectangle_laws
    {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set (ℝ × ℝ)} {f₁ f₂ k g U : ℝ × ℝ → ℝ}
    {a : ℝ × ℝ} {r B H E α β c η t d : ℝ}
    (hμ : μ.restrict S = (volume.restrict S).withDensity (fun z => ENNReal.ofReal (f₁ z)))
    (hν : ν.restrict S = (volume.restrict S).withDensity (fun z => ENNReal.ofReal (f₂ z)))
    (hf₁ : AEMeasurable f₁ (volume.restrict S)) (hf₁₀ : 0 ≤ᵐ[volume.restrict S] f₁)
    (hf₂ : AEMeasurable f₂ (volume.restrict S)) (hf₂₀ : 0 ≤ᵐ[volume.restrict S] f₂)
    (ht : 0 < t) (hr : r = Real.exp (-β / t))
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hE : 0 ≤ E) (hα : 0 ≤ α)
    (hd₁ : d ≤ α * β - η) (hd₂ : d ≤ c - 3 * β)
    (hk₀ : 0 ≤ᵐ[volume] k) (hmass : (∫ z, k z) = 1)
    (hs : ∀ z ∉ S, k z = 0) (hks : ∀ z, k z ≠ 0 → dist a z ≤ r)
    (hmod : ∀ z, dist a z ≤ r → |(f₁ a - f₂ a) - (f₁ z - f₂ z)| ≤
      H * Real.exp (η / t) * dist a z ^ α)
    (hg : MemLp g 2) (hU : MemLp U 2)
    (hgs : ∀ z ∉ Icc (a.1 - r) (a.1 + r) ×ˢ Icc (a.2 - r) (a.2 + r), g z = 0)
    (hgb : ∀ z, |g z| ≤ B / r ^ 4)
    (hkg : ∀ w, k w = rectangleLawTest g w)
    (hrect : ∀ᵐ z ∂volume, g z ≠ 0 → U z = rectangleLawDifference μ ν z)
    (henergy : Real.sqrt (∫ z, U z ^ 2) ≤ E * Real.exp (-c / t)) :
    |f₁ a - f₂ a| ≤ (H + 2 * B * E) * Real.exp (-d / t) := by
  let T := Icc (a.1 - r) (a.1 + r) ×ˢ Icc (a.2 - r) (a.2 + r)
  have hc : IsCompact T := isCompact_Icc.prod isCompact_Icc
  let : IsFiniteMeasure (volume.restrict T) :=
    isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  have hgT : IntegrableOn g T volume := (hg.restrict T).integrable one_le_two
  have hgi := hgT.integrable_of_forall_notMem_eq_zero hgs
  have hk : Integrable k := by
    by_contra hn
    rw [integral_undef hn] at hmass
    exact zero_ne_one hmass
  obtain ⟨hi, hpair⟩ :=
    rectangle_pairing_local_densities hμ hν hf₁ hf₁₀ hf₂ hf₂₀ hs hgi hkg hrect
  exact local_density_le_exp_of_primitive (f := fun z => f₁ z - f₂ z)
    ht hr hB hH hE hα hd₁ hd₂ hk hk₀ hmass hi hks hmod hg hU hgs hgb hpair henergy

end

end LSV.Calibration.Comparison
