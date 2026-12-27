/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalWindows
import LSV.StrongExistence.CanonicalLocalItoIntegral
import LSV.MartingalePrimitiveProduct
import LSV.DriftCorrectedProductAlgebra

/-!
# Three simultaneous bracket identities at a smaller stopping time
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV.Calibration.V5
noncomputable section

open ProbabilityTheory
namespace CIRLoading
namespace Mesh

variable {T : ℝ} {s t : Icc (0:ℝ) T}

open OriginalLSVCoefficientValues
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W k u : Icc (0:ℝ) d.T → Ω → ℝ}
  {X M N : Ω → C(Icc (0:ℝ) d.T,ℝ)} {L : Ω → Icc (0:ℝ) d.T}

def cut (L : Ω → Icc (0:ℝ) T) (X : Ω → C(Icc (0:ℝ) T,ℝ)) (t : Icc (0:ℝ) T) (w : Ω) :=
  X w (min t (L w))

def floorPath (L : Ω → Icc (0:ℝ) T) (X : Ω → C(Icc (0:ℝ) T,ℝ)) (r : ℝ)
    (t : Icc (0:ℝ) T) (w : Ω) := max r (cut L X t w)

theorem brackets [Fact (0 ≤ d.T)]
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (hk : IsStronglyProgressive ℱ k) (hu : IsStronglyProgressive ℱ u)
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le k) M)
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le u) N)
    {σ τ : ℕ → Ω → Icc (0:ℝ) d.T}
    (hMs : d.LocalBracketIntegralOnStops hT.le μ ℱ W (d.progressiveRealExtension hT.le k)
      (fun _ _ => 1) σ M)
    (hNs : d.LocalBracketIntegralOnStops hT.le μ ℱ W (d.progressiveRealExtension hT.le u)
      (fun _ _ => 1) τ N) (n : ℕ)
    (hσ : IsStoppingTime ℱ (fun w => (σ n w : WithTop (Icc (0:ℝ) d.T))))
    (hτ : IsStoppingTime ℱ (fun w => (τ n w : WithTop (Icc (0:ℝ) d.T))))
    (hL : IsStoppingTime ℱ (fun w => (L w : WithTop (Icc (0:ℝ) d.T))))
    (hl : ∀ w, L w ≤ σ n w) (hl' : ∀ w, L w ≤ τ n w)
    (G : Icc (0:ℝ) d.T → Ω → ℝ)
    (hG : ∀ w t, t.val ∈ Ioc 0 (L w).val → u t w = G t w*k t w) :
    let F := d.progressiveRealExtension hT.le k
    let θ := d.stoppedBracketDensity (fun _ _ => 1) L
    let q := fun s w => (F s w)^2*θ s w
    Martingale (cut L M) ℱ μ ∧ Martingale (cut L N) ℱ μ ∧
    (∀ t, MemLp (cut L N t) 2 μ) ∧
    Measurable (fun w : Ω × ℝ => q w.2 w.1) ∧
    Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))) ∧
    Martingale (fun t w => (cut L M t w)^2 - ∫ r in Ioc 0 t.val,q r w) ℱ μ ∧
    Martingale (fun t w => (cut L N t w)^2 -
      ∫ r in Ioc 0 t.val,(G (scalarTimeClamp d.T hT.le r) w)^2*q r w) ℱ μ ∧
    Martingale (fun t w => cut L M t w*cut L N t w -
      ∫ r in Ioc 0 t.val,G (scalarTimeClamp d.T hT.le r) w*q r w) ℱ μ := by
  intro F θ q
  let U := d.progressiveRealExtension hT.le u
  let Wl := fun t w => W (min t (L w)) w
  let Ml := cut L M
  let Nl := cut L N
  have hθm := d.stoppedBracketDensity_measurable (fun _ _ => (1 : ℝ)) measurable_const L
    (d.finite_stoppingTime_measurable ℱ L hL)
  have hθn (s w) : 0 ≤ θ s w := indicator_nonneg (fun _ _ => zero_le_one) _
  have hθae : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ θ z.2 z.1 :=
    ae_of_all _ (fun z => hθn z.2 z.1)
  have hFm := d.progressiveRealExtension_measurable hT.le ℱ k hk
  have hqm : Measurable (fun z : ℝ × Ω => q z.1 z.2) := (hFm.pow_const 2).mul hθm
  have hMl := hMs.martingale_at_smaller_stop (hT := hT) n hL hl
  have hNM := hNs.martingale_at_smaller_stop (hT := hT) n hL hl'
  have hMk := hI.finite_at_smaller_stop (hT := hT) hcomplete hW hWc hk hMs n hσ hL hl
  have hNI := hJ.finite_at_smaller_stop (hT := hT) hcomplete hW hWc hu hNs n hτ hL hl'
  obtain ⟨hWM,hW₂,hθi,hWQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ W
    hW.martingale hW.square_martingale hW.memLp_two hWc L hL
  have hqi : Integrable (fun z : Ω × ℝ => q z.2 z.1) (μ.prod (volume.restrict (Ioc 0 d.T))) :=
    d.bracketEnergy_memLp_integrable_square μ θ F hθm hθae hMk.integrand_memLp
  have hMQ := hMk.martingaleCompensator (hT := hT) hcomplete hWM hW₂
    (fun w => (hWc w).comp (continuous_id.min continuous_const)) hMl.stronglyAdapted
    (fun w => (M w).continuous.comp (continuous_id.min continuous_const)) hk hθm hθi hθae hWQ
  have hNQ := hNI.martingaleCompensator (hT := hT) hcomplete hWM hW₂
    (fun w => (hWc w).comp (continuous_id.min continuous_const)) hNM.stronglyAdapted
    (fun w => (N w).continuous.comp (continuous_id.min continuous_const)) hu hθm hθi hθae hWQ
  have hcrossBase : Martingale (fun t w => Wl t w*Wl t w-d.bracketDensityPrimitive θ t w) ℱ μ := by
    simpa only [pow_two] using hWQ
  have hcross := (d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ Wl Wl θ θ θ hWM hWM
    hθm hθm hθm hθi hθi (ae_of_all _ (fun z => ⟨hθn _ _,hθn _ _,by rw [pow_two]⟩))
    hWQ hWQ hcrossBase hW₂ hW₂ (fun w => (hWc w).comp (continuous_id.min continuous_const))
    (fun w => (hWc w).comp (continuous_id.min continuous_const)) k u Ml Nl
    hk hu hMk hNI hMl hNM).2
  rw [hcomplete] at hcross

  have he (s w) (hs : s ∈ Ioc 0 d.T) (h : θ s w ≠ 0) :
      U s w = G (scalarTimeClamp d.T hT.le s) w*F s w := by
    have ht : s ≤ (L w).val := by
      by_contra ht
      exact h (indicator_of_notMem (show s ∉ Iic (L w).val from ht) _)
    apply hG
    rw [scalarTimeClamp_value _ _ _ ⟨hs.1.le,hs.2⟩]
    exact ⟨hs.1,ht⟩
  refine ⟨hMl,hNM,hNI.integral_memLp,hqm.comp measurable_swap,hqi,hMQ,?_,?_⟩
  · convert hNQ using 1
    funext t w
    change (Nl t w)^2 - _ = (Nl t w)^2 - ∫ s in Ioc 0 t.val,(U s w)^2*θ s w
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    by_cases h : θ s w = 0
    · simp [q,h]
    rw [he s w ⟨hs.1,hs.2.trans t.2.2⟩ h,mul_pow,mul_assoc]
  convert hcross using 1
  funext t w
  change Ml t w*Nl t w - _ = Ml t w*Nl t w - ∫ s in Ioc 0 t.val,F s w*U s w*θ s w
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  by_cases h : θ s w = 0
  · simp [q,h]
  rw [he s w ⟨hs.1,hs.2.trans t.2.2⟩ h]
  dsimp only [q]
  ring

end Mesh
end CIRLoading

end
end LSV.Calibration.V5
