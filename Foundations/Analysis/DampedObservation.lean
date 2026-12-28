/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DampedPrimitive

/-! Propagation of a time-dependent homogeneous linear constraint on a
zero-trace evolution, by testing with a moving family of lifts. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] {T : ℝ}
  (S : V →L[ℝ] H) (R : W →L[ℝ] H)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "G" => zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0

private theorem tested_integral (f : ℝ → W) (hi : IntegrableOn f (Ioc 0 T))
    (v : W) {t : ℝ} (ht : t ∈ Θ) :
    (∫ s in Ioc 0 t, ⟪f s,v⟫_ℝ) = ⟪∫ r in (0:ℝ)..t, f r,v⟫_ℝ := by
  let L : W →L[ℝ] ℝ := (innerSL ℝ).flip v
  have he : Integrable f (volume.restrict (Ioc 0 t)) :=
    hi.mono_set (Ioc_subset_Ioc_right ht.2)
  rw [intervalIntegral.integral_of_le ht.1]
  exact L.integral_comp_comm he

theorem zeroTrace_movingTest_balance (hT : 0 < T) (g : G) (p : ℝ → V) (f : ℝ → W)
    (hi : IntegrableOn f (Ioc 0 T)) (v : W)
    (hp : ContinuousOn p Θ)
    {K : ℝ} (hK : ∀ s ∈ Θ, ∀ t ∈ Θ, ‖S (p s) - S (p t)‖ ≤ K*‖s-t‖)
    (hd : ∀ᵐ t ∂τ, HasDerivAt (fun s => ⟪S (g.val.1 t), S (p s)⟫_ℝ)
      (⟪f t,v⟫_ℝ - g.val.2 t (p t)) t)
    (t : Θ) : ⟪zeroTracePivotTrace hT.le S g t,S (p t.val)⟫_ℝ =
      ⟪∫ r in (0:ℝ)..t.val, f r,v⟫_ℝ := by
  have h := (zeroTracePivotTrace_balance hT S 0 g p (fun r => ⟪f r,v⟫_ℝ)
    hp hK (by simpa only [zero_add] using hd)).2 t
  rw [zero_add,inner_zero_left,sub_zero] at h
  exact h.trans (tested_integral f hi v t.property)

/-- A nonnegative damping of the observed field preserves its zero value.
Only scalar temporal derivatives of the lifted tests are required. -/
theorem zeroTrace_damped_observation (hT : 0 < T) (hR : Function.Injective R)
    (g : G) (p : W → ℝ → V) (y : ℝ → W) (b : ℝ → ℝ)
    (hb : ∀ᵐ t ∂τ, 0 ≤ b t)
    (hi : IntegrableOn (fun s => (-b s) • y s) (Ioc 0 T))
    (hy : ∀ᵐ t ∂τ, ∀ v, ⟪S (g.val.1 t), S (p v t)⟫_ℝ = ⟪R (y t),R v⟫_ℝ)
    (hp : ∀ v, ContinuousOn (p v) Θ)
    (hK : ∀ v, ∃ K : ℝ, ∀ s ∈ Θ, ∀ t ∈ Θ, ‖S (p v s) - S (p v t)‖ ≤ K*‖s-t‖)
    (hd : ∀ v, ∀ᵐ t ∂τ, HasDerivAt (fun s => ⟪S (g.val.1 t), S (p v s)⟫_ℝ)
      (⟪(-b t) • y t,v⟫_ℝ - g.val.2 t (p v t)) t) :
    ∀ᵐ t ∂τ, y t = 0 := by
  have ht := (mem_timeContinuousImageGraph_iff hT.le S (zeroTracePivotTrace hT.le S g)
    g.val.1).mp (zeroTracePivotTrace_spec hT.le S g).2.1
  apply observation_eq_zero_of_damped_primitive R hR y b hb hi
  filter_upwards [ht,hy,ae_restrict_mem measurableSet_Ioc] with t he hy' h
  obtain ⟨K,hK'⟩ := hK (y t)
  have heq := zeroTrace_movingTest_balance S hT g (p (y t)) _ hi (y t)
    (hp (y t)) hK' (hd (y t)) (clampTimeInterval hT.le t)
  rw [clampTimeInterval_apply_of_mem hT.le (Ioc_subset_Icc_self h)] at heq he
  rw [← heq,he,hy',real_inner_self_eq_norm_sq]

end DufetelleMath.Analysis
