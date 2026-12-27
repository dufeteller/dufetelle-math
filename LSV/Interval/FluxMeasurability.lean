/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Window

/-!
# Measurability along parameter curves

All quantities are evaluated using one Borel function of time and price.
The time dependence of the model coefficients is only measurable. In the
last integral a measurable realization of the scalar process is sufficient.
-/

open MeasureTheory Set Real
open scoped BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

/-- Boundedness is only required inside the physical domain. -/
structure Observable (d : Model) where
  k : Point → ℝ
  measurable : Measurable k
  bound : ℝ
  nonneg : 0 ≤ bound
  le : ∀ z ∈ d.domain, ‖k z‖ ≤ bound

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]
namespace Window
variable (W : Window P ι)

def current (z : Cylinder) : Point := (W.time z.1.1,z.1.2,z.2)

omit [Fintype ι] in
theorem current_measurable : Measurable W.current :=
  (W.time_continuous.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

def state (θ : ℝ → ι → ℝ) (w : ℝ × ℝ) :=
  (W.family w.1).fibre (θ w.1) w.2

theorem exponent_measurable {θ : ℝ → ι → ℝ} (hθ : Continuous θ) :
    Measurable (fun z : Cylinder => (W.state θ z.1).exponent z.2) := by
  have ht := W.time_continuous
  have hp (i : ι) := (W.test i).continuous
  have hu : Measurable (fun z : Cylinder => P.U (W.time z.1.1,z.2)) :=
    P.mU.comp ((ht.measurable.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  change Measurable (fun z : Cylinder =>
    (∑ i, θ z.1.1 i * W.test i (z.1.2,z.2)) / (W.time z.1.1)^2 -
      W.L / (W.time z.1.1)^2 * P.U (W.time z.1.1,z.2))
  fun_prop

theorem u_measurable {θ : ℝ → ι → ℝ} (hθ : Continuous θ) :
    Measurable (fun z : Cylinder => (W.state θ z.1).u z.2) := by
  have hm := (W.exponent_measurable hθ).exp
  have hz : Measurable (fun w : ℝ × ℝ => (W.state θ w).Z) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := d.factor)).measurable
  exact hm.div (hz.comp measurable_fst)

theorem mean_measurable {θ : ℝ → ι → ℝ} (hθ : Continuous θ) :
    Measurable (fun w : ℝ × ℝ => d.mean (W.time w.1) w.2 (W.state θ w).law) := by
  have hm := (W.u_measurable hθ).mul (d.mV.comp W.current_measurable)
  have he (w : ℝ × ℝ) : d.mean (W.time w.1) w.2 (W.state θ w).law =
      ∫ y, (W.state θ w).u y * d.V (W.current (w,y)) ∂d.factor :=
    (W.state θ w).average _
  simp_rw [he]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := d.factor)).measurable

theorem flux_measurable {θ : ℝ → ι → ℝ} (hθ : Continuous θ) (j : FluxKind) :
    Measurable (fun z : Cylinder => (W.state θ z.1).flux z.1.2 j z.2) := by
  have hu := W.u_measurable hθ
  have hv : Measurable (fun z : Cylinder => (W.state θ z.1).v z.1.2 z.2) :=
    hu.mul ((d.mV.comp W.current_measurable).div ((W.mean_measurable hθ).comp measurable_fst))
  cases j with
  | physical => exact hu
  | calibrated => exact hv
  | mixed => exact Real.continuous_sqrt.measurable.comp (hu.mul hv)

def pairing (j : FluxKind) (k : Observable d) (s : ℝ) (θ : ι → ℝ) (x : ℝ) :=
  ∫ y, k.k (W.time s,x,y) * ((W.family s).fibre θ x).flux x j y ∂d.factor

theorem pairing_measurable (j : FluxKind) (k : Observable d)
    {θ : ℝ → ι → ℝ} (hθ : Continuous θ) :
    Measurable (fun w : ℝ × ℝ => W.pairing j k w.1 (θ w.1) w.2) :=
  (((k.measurable.comp W.current_measurable).mul
    (W.flux_measurable hθ j)).stronglyMeasurable.integral_prod_right' (ν := d.factor)).measurable

theorem pairing_section (j : FluxKind) (k : Observable d) (s : ℝ) (θ : ι → ℝ) :
    Measurable (W.pairing j k s θ) := by
  have hm := W.pairing_measurable j k (θ := fun _ => θ) continuous_const
  simpa only [Function.comp_def] using hm.comp
    (show Measurable (fun x : ℝ => (s,x)) from measurable_const.prodMk measurable_id)

variable (Q : ℝ → ProbabilityMeasure ℝ)

def field (j : FluxKind) (k : Observable d) (s : ℝ) (θ : ι → ℝ) :=
  ∫ x, W.pairing j k s θ x ∂(Q s : Measure ℝ)

theorem field_measurable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (Z : ℝ → Ω → ℝ)
    (hZ : Measurable (Function.uncurry Z))
    (hQ : ∀ s, ν.map (Z s) = (Q s : Measure ℝ))
    (j : FluxKind) (k : Observable d) {θ : ℝ → ι → ℝ} (hθ : Continuous θ) :
    Measurable (fun s => W.field Q j k s (θ s)) := by
  have he (s : ℝ) : W.field Q j k s (θ s) =
      ∫ ω, W.pairing j k s (θ s) (Z s ω) ∂ν := by
    have hz : Measurable (Z s) := hZ.comp (measurable_const.prodMk measurable_id)
    rw [field,← hQ, integral_map hz.aemeasurable (W.pairing_section _ _ _ _).aestronglyMeasurable]
  have hm := (W.pairing_measurable j k hθ).comp (measurable_fst.prodMk hZ)
  simp_rw [he]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

end Window
end
end LSV.Interval
