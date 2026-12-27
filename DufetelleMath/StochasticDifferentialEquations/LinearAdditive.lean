/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The additive-noise scalar equation used for the exponential OU profile. -/

open Set
set_option autoImplicit false

namespace LSV

/-- The factor path depends only on the initial state and additive input
through the integrating-factor formula. The driving input can be any
continuous path. For constant volatility it is the scaled Brownian path. -/
noncomputable def ornsteinUhlenbeckResponse (κ θ x₀ : ℝ) (N : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-κ * t) * (x₀ + ∫ s in 0..t, Real.exp (κ * s) * (κ * (θ - N s))) + N t

theorem ornsteinUhlenbeckResponse_integral (κ θ x₀ : ℝ) (N : ℝ → ℝ)
    (hN : Continuous N) (t : ℝ) :
    ornsteinUhlenbeckResponse κ θ x₀ N t = x₀ + N t +
      ∫ s in 0..t, κ * (θ - ornsteinUhlenbeckResponse κ θ x₀ N s) := by
  let f : ℝ → ℝ := fun s => Real.exp (κ * s) * (κ * (θ - N s))
  let K : ℝ → ℝ := fun u => Real.exp (-κ * u) * (x₀ + ∫ s in 0..u, f s)
  have hf : Continuous f := by fun_prop
  have hK (u : ℝ) : HasDerivAt K (κ * (θ - (K u + N u))) u := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have he := ((hasDerivAt_id u).const_mul (-κ)).exp
    convert he.mul (hi.const_add x₀) using 1 <;> try rfl
    dsimp [K, f]
    rw [show -κ * u = -(κ * u) by ring, Real.exp_neg]
    have hp := Real.exp_pos (κ * u)
    field_simp
    ring
  have hK0 : K 0 = x₀ := by simp [K]
  have hci : Continuous (fun u => κ * (θ - (K u + N u))) :=
    continuous_const.mul (continuous_const.sub ((continuous_iff_continuousAt.2
      (fun u => (hK u).continuousAt)).add hN))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hK u)
    (hci.intervalIntegrable 0 t)
  change K t + N t = x₀ + N t + ∫ s in 0..t, κ * (θ - (K s + N s))
  rw [he, hK0]
  ring

/-- Two continuous solutions with the same initial value and additive noise
coincide path by path on the whole time interval. -/
theorem ornsteinUhlenbeck_pathwise_unique (κ θ x₀ T : ℝ)
    (N Y Z : ℝ → ℝ) (hY : Continuous Y) (hZ : Continuous Z)
    (hYe : ∀ t ∈ Icc 0 T, Y t = x₀ + N t + ∫ s in 0..t, κ * (θ - Y s))
    (hZe : ∀ t ∈ Icc 0 T, Z t = x₀ + N t + ∫ s in 0..t, κ * (θ - Z s)) :
    EqOn Y Z (Icc 0 T) := by
  intro t ht
  let g : ℝ → ℝ := fun u => Y u - Z u
  let f : ℝ → ℝ := fun u => -κ * g u
  have hg : Continuous g := hY.sub hZ
  have hf : Continuous f := continuous_const.mul hg
  have he (u) (hu : u ∈ Icc 0 T) : g u = ∫ s in 0..u, f s := by
    have elim : (fun s => f s) = fun s => κ * (θ - Y s) - κ * (θ - Z s) := by
      funext s
      dsimp [f, g]
      ring
    have hy : IntervalIntegrable (fun s => κ * (θ - Y s)) MeasureTheory.volume 0 u :=
      (continuous_const.mul (continuous_const.sub hY)).intervalIntegrable 0 u
    have hz : IntervalIntegrable (fun s => κ * (θ - Z s)) MeasureTheory.volume 0 u :=
      (continuous_const.mul (continuous_const.sub hZ)).intervalIntegrable 0 u
    rw [elim, intervalIntegral.integral_sub hy hz]
    dsimp [g]
    rw [hYe u hu, hZe u hu]
    ring
  have hd (u) (hu : u ∈ Icc 0 T) : HasDerivWithinAt g (f u) (Icc 0 T) u :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).hasDerivWithinAt.congr_of_mem he hu
  let H : ℝ → ℝ := fun u => Real.exp (κ * u) * g u
  have hH (u) (hu : u ∈ Ico 0 T) : HasDerivWithinAt H 0 (Ici u) u := by
    apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ (Icc_mem_nhdsGE_of_mem hu)
    have h := (((hasDerivAt_id u).const_mul κ).exp.hasDerivWithinAt (s := Icc 0 T)).mul
      (hd u (mem_Icc_of_Ico hu))
    convert h using 1 <;> try rfl
    dsimp [f]
    ring
  have hHc : Continuous H := by fun_prop
  have hh := constant_of_has_deriv_right_zero hHc.continuousOn hH t ht
  have hg0 : g 0 = 0 := by rw [he 0 ⟨le_rfl, ht.1.trans ht.2⟩, intervalIntegral.integral_same]
  have hzero : H t = 0 := hh.trans (by simp [H, hg0])
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp hzero).resolve_left (Real.exp_ne_zero _)

end LSV
