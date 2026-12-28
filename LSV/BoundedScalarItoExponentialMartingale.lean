/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.BoundedScalarItoTransform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Martingale exponentials of bounded scalar Itô data with the exact half-bracket drift. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV

/-- The exponential is a martingale when the actual drift is minus half
its bracket density and the transformed noise has the exact compensators. -/
theorem BoundedScalarItoData.exponential_martingale_of_compensators
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (X : BoundedScalarItoData μ ℱ R L)
    (N : Icc (0 : ℝ) T → Ω → ℝ) (hN : Martingale N ℱ μ) (hN₂ : ∀ t, MemLp (N t) 2 μ)
    (hNa : Martingale (fun t w => (N t w)^2-
      ∫ r in Ioc 0 t.val,(Real.exp (X.state (scalarTimeClamp T hT r) w))^2*(X.diff r w)^2) ℱ μ)
    (hMN : Martingale (fun t w => X.mart t w*N t w-
      ∫ r in Ioc 0 t.val,Real.exp (X.state (scalarTimeClamp T hT r) w)*(X.diff r w)^2) ℱ μ)
    {Amax : ℝ} (hAmax : 0 ≤ Amax)
    (hA : ∀ᵐ w ∂μ,
      Continuous (fun t : Icc (0 : ℝ) T => ∫ r in Ioc 0 t.val,(X.diff r w)^2) ∧
      Monotone (fun t : Icc (0 : ℝ) T => ∫ r in Ioc 0 t.val,(X.diff r w)^2) ∧
      ∀ t : Icc (0 : ℝ) T, |∫ r in Ioc 0 t.val,(X.diff r w)^2| ≤ Amax)
    (hDrift : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 T)), X.drift z.2 z.1 = -(X.diff z.2 z.1)^2/2) :
    Martingale (fun t w => Real.exp (X.state t w)) ℱ μ := by
  let : Fact (0 ≤ T) := ⟨hT⟩
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  let G (t : Icc (0 : ℝ) T) (w : Ω) := Real.exp (X.state t w)
  have hGa : StronglyAdapted ℱ G := fun t => Real.continuous_exp.comp_stronglyMeasurable (X.adapted t)
  have hGi : Integrable (G t₀) μ := (integrable_const (Real.exp R)).mono' ((hGa t₀).mono (ℱ.le t₀)).aestronglyMeasurable (by
    filter_upwards [X.bound] with w hw
    rw [show G t₀ w = Real.exp (X.state t₀ w) from rfl,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hw t₀).1).2)
  have hDiff (t : Icc (0 : ℝ) T) : G t-G t₀ =ᵐ[μ] N t-N t₀ := by
    have hTransform := X.transform_eq_of_compensators hT μ ℱ hR hL Real.exp Real.contDiff_exp N hN hN₂
      (by simpa only [Real.deriv_exp] using hNa) (by simpa only [Real.deriv_exp] using hMN)
      Amax hAmax hA t₀ t t.2.1
    have hSub : μ.prod (volume.restrict (Ioc t₀.val t.val)) ≤ μ.prod (volume.restrict (Ioc 0 T)) :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.2.2) le_rfl)
    have hRe := Measure.ae_ae_of_ae_prod (ae_mono hSub hDrift)
    filter_upwards [hTransform,hRe] with w hW hd
    have hZ : (∫ r in Ioc t₀.val t.val, deriv Real.exp (X.state (scalarTimeClamp T hT r) w)*X.drift r w+
        deriv (deriv Real.exp) (X.state (scalarTimeClamp T hT r) w)/2*(X.diff r w)^2) = 0 := by
      calc
        _ = ∫ r in Ioc t₀.val t.val, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hd] with r hr
          rw [hr,Real.deriv_exp,Real.deriv_exp]
          ring
        _ = _ := integral_zero _ _
    change G t w-G t₀ w = N t w-N t₀ w
    exact hW.trans (by rw [hZ,add_zero])
  let C := G t₀-N t₀
  have hC : Martingale (fun _ => C) ℱ μ :=
    martingale_const_fun ℱ μ ((hGa t₀).sub (hN.stronglyAdapted t₀)) (hGi.sub (hN.integrable t₀))
  apply (hN.add hC).congr hGa
  intro t
  filter_upwards [hDiff t] with w hw
  change N t w+(G t₀ w-N t₀ w) = G t w
  change G t w-G t₀ w = N t w-N t₀ w at hw
  linarith

end LSV
