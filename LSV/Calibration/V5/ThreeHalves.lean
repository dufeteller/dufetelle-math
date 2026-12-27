/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalSign
import LSV.Calibration.V5.FactorRealization

/-!
# The three-halves SDE driven by the reflected CIR noise
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace LSV.Calibration.V5
noncomputable section

open ProbabilityTheory
namespace CIRLoading
open LSV.Interval (pathHorizon integral_version)
open Mesh



open OriginalLSVCoefficientValues
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W k u : Icc (0:ℝ) d.T → Ω → ℝ}
  {X M N : Ω → C(Icc (0:ℝ) d.T,ℝ)} {L : Ω → Icc (0:ℝ) d.T}


def drift3 (H : Inputs) (g v : ℝ) := H.κ*v - (H.κ*H.θ-H.σ^2)/g^2*v^2
def diffusion3 (H : Inputs) (g v : ℝ) := H.σ/g*v^(3/2:ℝ)

/-- The noise argument is the Brownian driver of the three-halves factor. -/
def ThreeHalves (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) (H : Inputs) (g : ℝ)
    (μ : Measure Ω) (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (B V : Icc (0:ℝ) d.T → Ω → ℝ) : Prop :=
  FiniteHorizonBrownian d.T hT.le μ ℱ B ∧ StronglyAdapted ℱ V ∧
  (∀ᵐ w ∂μ, Continuous (V · w) ∧ ∀ t, 0 < V t w) ∧
  ∃ N : Ω → C(Icc (0:ℝ) d.T,ℝ),
    d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ B
      (d.progressiveRealExtension hT.le (fun t w => diffusion3 H g (V t w))) N ∧
    ∀ᵐ w ∂μ, ∀ t, V t w = V ⟨0,le_rfl,hT.le⟩ w + N w t +
      ∫ x in Ioc 0 t.val, drift3 H g (V (scalarTimeClamp d.T hT.le x) w)

theorem three_halves (H : Inputs) {g : ℝ} (hg : 0 < g)
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (hx : StronglyAdapted ℱ (fun t w => X w t)) (hp : ∀ᵐ w ∂μ, ∀ t, 0 < X w t)
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t w => H.σ*√(X w t))) M)
    (he : ∀ᵐ w ∂μ, ∀ t, X w t = X w ⟨0,le_rfl,hT.le⟩ +
      (∫ x in Ioc 0 t.val,H.κ*(H.θ-X w (scalarTimeClamp d.T hT.le x))) + M w t) :
    ThreeHalves d hT H g μ ℱ (fun t w => -W t w) (fun t w => reciprocal g (X w t)) := by
  let k := fun t w => H.σ*√(X w t)
  let u := fun t w => Mesh.slope g (X w t)*k t w
  let V := fun t w => reciprocal g (X w t)
  let t₀ : Icc (0:ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let c := scalarTimeClamp d.T hT.le
  let b := fun x w => H.κ*(H.θ-X w (c x))
  have hxp := hx.isStronglyProgressive_of_continuous (fun w => (X w).continuous)
  have hk : IsStronglyProgressive ℱ k := fun t =>
    (measurable_const.mul (hxp t).measurable.sqrt).stronglyMeasurable
  have hu : IsStronglyProgressive ℱ u := fun t =>
    ((measurable_const.div ((hxp t).measurable.pow_const 2)).mul (hk t).measurable).stronglyMeasurable
  have hkc (w) : Continuous (k · w) := continuous_const.mul (X w).continuous.sqrt
  have hv : ∀ᵐ w ∂μ, Continuous (V · w) ∧ ∀ t, 0 < V t w := by
    filter_upwards [hp] with w hw
    exact ⟨continuous_const.div (X w).continuous (fun t => (hw t).ne'),
      fun t => div_pos (sq_pos_of_pos hg) (hw t)⟩
  have heᵤ : ∀ᵐ w ∂μ, IntegrableOn
      (fun x => (d.progressiveRealExtension hT.le u x w)^2) (Ioc 0 d.T) := by
    filter_upwards [hp] with w hw
    have hc : Continuous (u · w) :=
      (continuous_const.div ((X w).continuous.pow 2)
        (fun t => (sq_pos_of_pos (hw t)).ne')).mul (hkc w)
    exact (((hc.comp c.continuous).pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  obtain ⟨N,hN⟩ := brownian_exists_continuous_local_unitClockIntegral_of_ae
    (d := d) (hT := hT) μ ℱ W u hW hWc hu heᵤ
  rw [hcomplete] at hN
  have hb (w) : Continuous (b · w) :=
    continuous_const.mul (continuous_const.sub ((X w).continuous.comp c.continuous))
  have hi := Mesh.full (hT := hT) hcomplete hW hWc hk hu hI hN hx b
    (ae_of_all _ (fun w => ⟨(hb w).measurable,(hb w).integrableOn_Icc.mono_set Ioc_subset_Icc_self⟩))
    (he.mono (fun w hw t => (hw t).trans (add_right_comm ..))) g (fun _ _ => rfl) hkc hp
  have hm : Measurable (diffusion3 H g) := by unfold diffusion3; fun_prop
  have hV : StronglyAdapted ℱ V := fun t =>
    (measurable_const.div (hx t).measurable).stronglyMeasurable
  refine ⟨reflect_brownian (hT := hT) hW,hV,hv,N,?_,?_⟩
  · have hVp : IsStronglyProgressive ℱ V := fun t =>
      (measurable_const.div (hxp t).measurable).stronglyMeasurable
    apply integral_version (reflect (hT := hT) hN) hcomplete
      (d.progressiveRealExtension_measurable hT.le ℱ _
        (fun t => (hm.comp (hVp t).measurable).stronglyMeasurable))
    filter_upwards [hp] with w hw
    apply ae_of_all
    intro x
    change -(Mesh.slope g (X w (c x))*(H.σ*√(X w (c x)))) = diffusion3 H g (V (c x) w)
    rw [mul_comm,Mesh.slope,transformed_diffusion H hg (hw _),neg_mul,neg_neg]
    rfl
  have hD (w) (hw : Continuous (V · w)) :
      Continuous (fun t => drift3 H g (V t w)) := by unfold drift3; fun_prop
  apply ae_all_eq_of_continuous
  · filter_upwards [hv] with w hw
    have hc := (hD w hw.1).comp c.continuous
    exact ⟨hw.1,(continuous_const.add (N w).continuous).add
      (d.progressivePrimitive_continuous hT.le (fun t z => drift3 H g (V t z)) w
        (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self))⟩
  intro t
  filter_upwards [hp,hi t] with w hw hh
  have hxc := (X w).continuous.comp c.continuous
  have ha : Continuous (fun x => Mesh.slope g (X w (c x))*b x w) :=
    (continuous_const.div (hxc.pow 2) (fun x => (sq_pos_of_pos (hw (c x))).ne')).mul (hb w)
  have hd : Continuous (fun x => curvature g (X w (c x))*(k (c x) w)^2) :=
    (continuous_const.div (hxc.pow 3) (fun x => (pow_pos (hw (c x)) 3).ne')).mul
      (((hkc w).comp c.continuous).pow 2)
  have hf : (∫ x in Ioc 0 t.val,drift3 H g (V (c x) w)) =
      (∫ x in Ioc 0 t.val,Mesh.slope g (X w (c x))*b x w)+
      (∫ x in Ioc 0 t.val,curvature g (X w (c x))*(k (c x) w)^2) := by
    rw [← integral_add (ha.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hd.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only [V,drift3,Mesh.slope,b,curvature,k]
    rw [← transformed_drift H hg (hw (c x))]
    ring
  change V t w = V t₀ w + N w t + ∫ x in Ioc 0 t.val,drift3 H g (V (c x) w)
  rw [hf]
  exact (sub_eq_iff_eq_add'.mp hh).trans (by dsimp only [V,t₀,c,k,progressiveRealExtension]; ring)

end CIRLoading

end
end LSV.Calibration.V5
