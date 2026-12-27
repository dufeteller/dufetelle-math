/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalStopped

/-!
# Reciprocal Itô formula with pathwise finite energy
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



open OriginalLSVCoefficientValues
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W k u : Icc (0:ℝ) d.T → Ω → ℝ}
  {X M N : Ω → C(Icc (0:ℝ) d.T,ℝ)} {L : Ω → Icc (0:ℝ) d.T}


theorem full
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (hk : IsStronglyProgressive ℱ k) (hu : IsStronglyProgressive ℱ u)
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le k) M)
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le u) N)
    (hx : StronglyAdapted ℱ (fun t w => X w t))
    (b : ℝ → Ω → ℝ) (hb : ∀ᵐ w ∂μ, Measurable (b · w) ∧ IntegrableOn (b · w) (Ioc 0 d.T))
    (he : ∀ᵐ w ∂μ, ∀ t, X w t = X w ⟨0,le_rfl,hT.le⟩ + M w t + primitive (b · w) t)
    (g : ℝ) (hs : ∀ t w, u t w = slope g (X w t)*k t w)
    (hkc : ∀ w, Continuous (k · w)) (hp : ∀ᵐ w ∂μ, ∀ t, 0 < X w t)
    (t : Icc (0:ℝ) d.T) :
    ∀ᵐ w ∂μ,
      reciprocal g (X w t) - reciprocal g (X w ⟨0,le_rfl,hT.le⟩) =
        N w t + (∫ x in Ioc 0 t.val,slope g (X w (scalarTimeClamp d.T hT.le x))*b x w) +
        (∫ x in Ioc 0 t.val,curvature g (X w (scalarTimeClamp d.T hT.le x))*
          (d.progressiveRealExtension hT.le k x w)^2) := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let F := d.progressiveRealExtension hT.le k
  let U := fun t w => (k t w)^2
  have hc (w) : Continuous (F · w) := (hkc w).comp (scalarTimeClamp d.T hT.le).continuous
  have hi (w) : IntegrableOn (fun x => (F x w)^2) (Ioc 0 d.T) :=
    ((hc w).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let C (w : Ω) : C(Icc (0:ℝ) d.T,ℝ) :=
    ⟨fun t => primitive (fun x => (F x w)^2) t,d.progressivePrimitive_continuous hT.le U w (hi w)⟩
  have ha : StronglyAdapted ℱ (fun t w => C w t) :=
    d.progressivePrimitive_adapted hT.le ℱ U (fun t => (hk t).pow 2)
  have hn (w t) : 0 ≤ C w t := integral_nonneg (fun _ => sq_nonneg _)
  obtain ⟨χ,hχ,hχend,hB⟩ := windows hT.le X M C hx hI.stronglyAdapted ha hp hn
  obtain ⟨σ,hσ,hsmono,hσend,hM⟩ := hI
  obtain ⟨τ,hτ,htmono,hτend,hN⟩ := hJ
  let L n w := min (min (σ n w) (τ n w)) (χ n w)
  have hL (n) : IsStoppingTime ℱ (fun w => (L n w : WithTop (Icc (0:ℝ) d.T))) := by
    simpa only [L,WithTop.coe_min] using ((hσ n).min (hτ n)).min (hχ n)
  have hall (n : ℕ) := stopped (hT := hT) (L := L n) hcomplete hW hWc hk hu
    ⟨σ,hσ,hsmono,hσend,hM⟩ ⟨τ,hτ,htmono,hτend,hN⟩ hM hN n (hσ n) (hτ n)
    (hL n) (fun _ => (min_le_left _ _).trans (min_le_left _ _))
    (fun _ => (min_le_left _ _).trans (min_le_right _ _)) hx b hb he g hs
    (R := n+1) (by positivity) (fun w hw r hr => hB n w
      (hw.trans_le (show (L n w).val ≤ (χ n w).val from min_le_right _ _))
      r (hr.trans (min_le_right _ _))) t
  filter_upwards [ae_all_iff.mpr hall,hσend,hτend,hχend] with w hw h₁ h₂ h₃
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  obtain ⟨m,hm,hu,hv⟩ := (h₃.and ((eventually_ge_atTop i).and (eventually_ge_atTop j))).exists
  apply hw m
  change min (min (σ m w).val (τ m w).val) (χ m w).val = _
  rw [hi m hu,hj m hv,hm,min_self,min_self]

end Mesh
end CIRLoading

end
end LSV.Calibration.V5
