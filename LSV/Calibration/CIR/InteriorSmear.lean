/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorLower

/-!
# Transferring the quadratic bound to a weighted occupation measure
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open ProbabilityTheory
variable {n : ℕ} {p z : Cell} {C O : Set Point} {δ : ℝ}

variable {Q : Kernel ℝ Cell} [IsMarkovKernel Q] {w : Point → ℝ} {a : Cell → Cell}


abbrev law (T : ℝ) (Q : Kernel ℝ Cell) := times T ⊗ₘ Q

def lift (a : Cell → Cell) (v : Point) := (v.1,a v.2)

theorem lift_meas (ha : Measurable a) : Measurable (lift a) :=
  measurable_fst.prodMk (ha.comp measurable_snd)

def target (T : ℝ) (Q : Kernel ℝ Cell) (w : Point → ℝ) (a : Cell → Cell) :=
  ((law T Q).withDensity (fun v => ENNReal.ofReal (w v))).map (lift a)

def smear (Q : Kernel ℝ Cell) (w : Point → ℝ) (a : Cell → Cell)
    (n : ℕ) (p : Point) := ∫ b, w (p.1,b)*product n (a b) p.2 ∂Q p.1

theorem lower (hw : Integrable w (law T Q)) (hp : ∀ᵐ b ∂law T Q, 0 ≤ w b)
    (ha : Measurable a) (hR : ∀ᵐ b ∂law T Q, w b ≠ 0 → inside R (a b.2))
    (hf : ∀ n, Integrable (smear Q w a n) (slab T R)) :
    Lower (target T Q w a) (slab T R) (smear Q w a) := by
  intro C O hc ho hco
  obtain ⟨δ,hδ,hd⟩ := hc.exists_cthickening_subset_open ho hco
  have hm := (lift_meas ha) hc.measurableSet
  have hg (b : Point) : (lift a ⁻¹' C).indicator w b =
      C.indicator (fun _ => (1:ℝ)) (lift a b)*w b := by
    by_cases h : lift a b ∈ C <;> simp [indicator,h]
  have he : (target T Q w a).real C = ∫ b, (lift a ⁻¹' C).indicator w b ∂law T Q := by
    rw [target,measureReal_def,Measure.map_apply (lift_meas ha) hc.measurableSet,
      withDensity_apply _ hm,integral_indicator hm,← ofReal_integral_eq_lintegral_ofReal
        hw.integrableOn (ae_restrict_of_ae hp),ENNReal.toReal_ofReal
          (integral_nonneg_of_ae (ae_restrict_of_ae hp))]
  filter_upwards [Compensation.shrink.eventually (gt_mem_nhds hδ)] with n hn
  rw [he,Measure.integral_compProd (hw.indicator hm),← integral_indicator ho.measurableSet,
    integral_prod _ ((hf n).indicator ho.measurableSet)]
  refine integral_mono_ae (hw.indicator hm).integral_compProd
    ((hf n).indicator ho.measurableSet).integral_prod_left ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd hp,Measure.ae_ae_of_ae_compProd hR,
    ((Measure.integrable_compProd_iff hw.1).mp hw).1] with t hp' hR' hi
  simp_rw [hg]
  exact testing_below hc.measurableSet ho.measurableSet hd hn ha hi hp' hR'

theorem target_ac {g : ℕ → Point → ℝ}
    (hw : Integrable w (law T Q)) (hp : ∀ᵐ b ∂law T Q, 0 ≤ w b)
    (ha : Measurable a) (hR : ∀ᵐ b ∂law T Q, w b ≠ 0 → inside R (a b.2))
    (hf : ∀ n, Integrable (smear Q w a n) (slab T R))
    (hg : ∀ n, Integrable (g n) (slab T R))
    (hl : ∀ n, ∀ᵐ z ∂slab T R, smear Q w a n z ^ 2 ≤ g n z)
    (hb : ∀ n, (∫ z, g n z ∂slab T R) ≤ K) :
    target T Q w a ≪ slab T R := by
  let : IsFiniteMeasure ((law T Q).withDensity (fun v => ENNReal.ofReal (w v))) :=
    isFiniteMeasure_withDensity_ofReal hw.2
  have : IsFiniteMeasure (target T Q w a) := by unfold target; infer_instance
  exact ac_of_bound hf hg hl hb (lower hw hp ha hR hf)

end InteriorDensity


end
end LSV.Calibration.CIR
