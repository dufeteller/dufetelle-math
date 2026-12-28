/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.CompactDamping

/-! Reconstruction of a zero-trace evolution from moving tests.
The observation and its weak derivative can take values in different spaces. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {T : ℝ}
  (hT : 0 ≤ T) (S : V →L[ℝ] H) (J : W →L[ℝ] W →L[ℝ] ℝ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "G" => zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0
local notation "G₀" => zeroTraceTimeGraph (μ := τ) J 0
local notation "π₀" => projIcc 0 T hT
local notation "X" => Lp W 2 τ
local notation "Y" => Lp (W →L[ℝ] ℝ) 2 τ

include hT in
theorem mem_zeroTraceTimeGraph_of_moving_tests (g : G) (p : W → ℝ → V) (x : X) (w : Y)
    (hx : ∀ᵐ t ∂τ, ∀ v, J (x t) v = ⟪S (g.val.1 t), S (p v t)⟫_ℝ)
    (hp : ∀ v, ContinuousOn (p v) Θ)
    (hk : ∀ v, ∃ K : ℝ, ∀ s ∈ Θ, ∀ t ∈ Θ, ‖S (p v s) - S (p v t)‖ ≤ K*‖s-t‖)
    (hd : ∀ v, ∀ᵐ t ∂τ, HasDerivAt (fun s => ⟪S (g.val.1 t),S (p v s)⟫_ℝ)
      (w t v - g.val.2 t (p v t)) t) :
    (x,w) ∈ G₀ := by
  refine (mem_zeroTraceTimeGraph J 0 x w).mpr ?_
  rcases hT.eq_or_lt with h | ht
  · have hm : τ = 0 := by rw [← h,Ioc_self,Measure.restrict_empty]
    simp [hm]
  have htr := (mem_timeContinuousImageGraph_iff ht.le S (zeroTracePivotTrace ht.le S g)
    g.val.1).mp (zeroTracePivotTrace_spec ht.le S g).2.1
  have hw : Integrable w τ := (Lp.memLp w).integrable (by norm_num)
  filter_upwards [htr,hx,ae_restrict_mem measurableSet_Ioc] with t he hy hit
  ext v
  obtain ⟨K,hK⟩ := hk v
  have h := (zeroTracePivotTrace_balance ht S 0 g (p v) (fun r => w r v)
    (hp v) hK (by simpa only [zero_add] using hd v)).2 (clampTimeInterval ht.le t)
  rw [zero_add,inner_zero_left,sub_zero,
    clampTimeInterval_apply_of_mem ht.le (Ioc_subset_Icc_self hit)] at h
  rw [clampTimeInterval_apply_of_mem ht.le (Ioc_subset_Icc_self hit)] at he
  let e : (W →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  change J (x t) v = e (∫ s in (0:ℝ)..t, w s ∂τ)
  rw [hy,← e.intervalIntegral_comp_comm hw.intervalIntegrable,
    intervalIntegral.integral_of_le hit.1.le,Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hit.2)]
  exact (congrArg (fun z => ⟪z,S (p v t)⟫_ℝ) he.symm).trans h

end DufetelleMath.Analysis
