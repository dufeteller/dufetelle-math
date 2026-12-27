/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalSums

/-!
# Itô identity up to a common bounded stop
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
  {M N A G : Icc (0:ℝ) T → Ω → ℝ} {q : ℝ → Ω → ℝ} {R : ℝ}

theorem reciprocal_ito (hT : 0 ≤ T) (hst : s ≤ t) (g : ℝ)
    (Y : Icc (0:ℝ) T → Ω → ℝ) (b : ℝ → Ω → ℝ)
    (ha : StronglyAdapted ℱ Y) (hm : Measurable (fun z : Icc (0:ℝ) T × Ω => Y z.1 z.2))
    (hY : ∀ᵐ w ∂μ, Continuous (Y · w) ∧ ∀ u, 0 < Y u w)
    (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ) (hN₂ : ∀ t, MemLp (N t) 2 μ)
    (hMc : ∀ᵐ w ∂μ, Continuous (M · w))
    (hMa : Martingale (fun t w => (M t w)^2 - ∫ r in Ioc 0 t.val,q r w) ℱ μ)
    (hNa : Martingale (fun t w => (N t w)^2 -
      ∫ r in Ioc 0 t.val,(slope g (Y (scalarTimeClamp T hT r) w))^2*q r w) ℱ μ)
    (hMN : Martingale (fun t w => M t w*N t w -
      ∫ r in Ioc 0 t.val,slope g (Y (scalarTimeClamp T hT r) w)*q r w) ℱ μ)
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 T))))
    (hbi : ∀ᵐ w ∂μ, Measurable (b · w) ∧ IntegrableOn (b · w) (Ioc 0 T))
    (he : ∀ᵐ w ∂μ, ∀ u v, Y v w-Y u w =
      M v w-M u w+(primitive (b · w) v-primitive (b · w) u))
    (hR : 1 ≤ R)
    (hbound : ∀ᵐ w ∂μ, Continuous (primitive (T := T) (q · w)) ∧
      Monotone (primitive (T := T) (q · w)) ∧ ∀ u, |M u w| ≤ R ∧
        |primitive (q · w) u| ≤ R ∧ |slope g (Y u w)| ≤ R ∧ |curvature g (Y u w)| ≤ R) :
    ∀ᵐ w ∂μ, reciprocal g (Y t w) - reciprocal g (Y s w) =
      (N t w-N s w) + (∫ x in Ioc s.val t.val,slope g (Y (scalarTimeClamp T hT x) w)*b x w) +
        (∫ x in Ioc s.val t.val,curvature g (Y (scalarTimeClamp T hT x) w)*q x w) := by
  let G := fun u w => slope g (Y u w)
  let H := fun u w => curvature g (Y u w)
  let A (u : Icc (0:ℝ) T) w := primitive (q · w) u
  have hQ : Martingale (fun u w => (M u w)^2-A u w) ℱ μ := hMa
  have hGa : StronglyAdapted ℱ G := fun u =>
    (measurable_const.div ((ha u).measurable.pow_const 2)).stronglyMeasurable
  have hGm : Measurable (fun z : Icc (0:ℝ) T × Ω => G z.1 z.2) :=
    measurable_const.div (hm.pow_const 2)
  have hGc : ∀ᵐ w ∂μ, Continuous (G · w) := hY.mono (fun _ hw =>
    continuous_const.div (hw.1.pow 2) (fun u => (sq_pos_of_pos (hw.2 u)).ne'))
  have hHa : StronglyAdapted ℱ H := fun u =>
    (measurable_const.div ((ha u).measurable.pow_const 3)).stronglyMeasurable
  have h₀ : 0 ≤ R := zero_le_one.trans hR
  have h₁ := quadratic hst hM hQ hMc (hbound.mono (fun _ h => h.1))
    (G := fun _ _ => 1) (fun _ => stronglyMeasurable_const) h₀
    (hbound.mono (fun _ h => ⟨h.2.1,fun u =>
      ⟨(h.2.2 u).1,(h.2.2 u).2.1,by simpa only [abs_one] using hR⟩⟩))
  have h₂ := quadratic hst hM hQ hMc (hbound.mono (fun _ h => h.1)) hHa h₀
    (hbound.mono (fun _ h => ⟨h.2.1,fun u =>
      ⟨(h.2.2 u).1,(h.2.2 u).2.1,(h.2.2 u).2.2.2⟩⟩))
  have h₃ := linear hT hst hM hN
    (bounded hM.stronglyAdapted (hbound.mono (fun _ h u => (h.2.2 u).1)))
    hN₂ hMa hNa hMN hqm hqi hGa hGm hGc (hbound.mono (fun _ h u => (h.2.2 u).2.2.1))
  obtain ⟨f,hf,hs⟩ := three h₁ h₂ h₃
  filter_upwards [hs,hY,hMc,hbi,hqi.prod_right_ae,he] with w hw hy hc hb hq hu
  exact identity (q := (q · w)) hT hst g hy.1 hy.2 hc hb.1 hb.2
    (hqm.comp (measurable_const.prodMk measurable_id)) hq hu hf
    (by simpa only [one_mul,A] using hw.1) hw.2.1 hw.2.2

end Mesh
end CIRLoading

end
end LSV.Calibration.V5
