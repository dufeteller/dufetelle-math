/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WholeVolumeAffineTimeGraph
import Foundations.Analysis.WeakPivotEnergyBudget

/-! The initial-pivot estimate on an actual affine zero-trace graph. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ}

local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "G" S => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 : Type _)

/-- The continuous pivot representative of the affine initial condition. -/
noncomputable def affineZeroTracePivot (hT : 0 ≤ T) (S : V →L[ℝ] H) (u₀ : V) (g : G S) :
    C(Icc (0 : ℝ) T,H) :=
  ContinuousMap.const (Icc (0 : ℝ) T) (S u₀)+zeroTracePivotTrace hT S g

@[simp]
theorem affineZeroTracePivot_initial (hT : 0 ≤ T) (S : V →L[ℝ] H) (u₀ : V) (g : G S) :
    affineZeroTracePivot hT S u₀ g ⟨0,left_mem_Icc.mpr hT⟩ = S u₀ := by
  change S u₀+zeroTracePivotTrace hT S g ⟨0,left_mem_Icc.mpr hT⟩ = _
  rw [(zeroTracePivotTrace_spec hT S g).1,add_zero]

/-- The actual affine graph has a Gårding estimate with its initial norm
measured entirely in the physical pivot. -/
theorem affineZeroTracePivot_garding_budget {κ k : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hk : 0 ≤ k)
    (S : V →L[ℝ] H) (u₀ : V) (g : G S) (f : Lp Y 2 τ)
    (hG : ∀ᵐ t ∂τ, g.val.2 t (u₀+g.val.1 t)+κ*‖u₀+g.val.1 t‖^2 ≤
      f t (u₀+g.val.1 t)+k/2*‖S (u₀+g.val.1 t)‖^2) :
    let B := ‖S u₀‖^2/2+(∫ t in Ioc 0 T, ‖f t‖^2/(2*κ))
    ‖affineZeroTracePivot hT S u₀ g‖^2 ≤ 2*B*Real.exp (k*T) ∧
      (∫ t in Ioc 0 T, ‖u₀+g.val.1 t‖^2) ≤ (2/κ)*B*(1+k*T*Real.exp (k*T)) := by
  intro B
  let r := affineZeroTracePivot hT S u₀ g
  let tr (t : ℝ) := r (clampTimeInterval hT t)
  obtain ⟨u,w,hw,mw,hp,htr,hu,hwe⟩ := exists_wholeVolume_affineTimeGraph_representatives hT S u₀ g
  have hre : tr 0 = S u₀ := by
    change r (clampTimeInterval hT 0) = _
    rw [clampTimeInterval_apply_of_mem hT (left_mem_Icc.mpr hT),affineZeroTracePivot_initial]
  have he : ∀ᵐ t ∂τ, w t (u t)+κ*‖u t‖^2 ≤ f t (u t)+k/2*‖tr t‖^2 := by
    filter_upwards [hG,htr,hu,hwe] with t ht ht' hut hwt
    change tr t = _ at ht'
    rwa [ht',hut,hwt]
  have h := weakPivotEnergy_garding_budget hT hκ hk S u₀ u tr
    (r.continuous.comp (clampTimeInterval hT).continuous) hw mw (Lp.memLp f) hp htr he
  dsimp only at h
  rw [hre] at h
  refine ⟨?_,?_⟩
  · have hB : 0 ≤ 2*B*Real.exp (k*T) := by
      dsimp only [B]
      have hn : 0 ≤ (∫ t in Ioc 0 T, ‖f t‖^2/(2*κ)) := integral_nonneg (fun _ => by positivity)
      positivity
    have hb : ‖r‖ ≤ Real.sqrt (2*B*Real.exp (k*T)) := by
      apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr
      intro t
      refine (Real.le_sqrt (norm_nonneg _) hB).mpr ?_
      have ht := h.1 t.val t.property
      change ‖r (clampTimeInterval hT t.val)‖^2 ≤ _ at ht
      rwa [clampTimeInterval_apply_of_mem hT t.property,Subtype.eta] at ht
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (Real.sq_sqrt hB)
  · have hI : (∫ t in Ioc 0 T, ‖u t‖^2) = ∫ t in Ioc 0 T, ‖u₀+g.val.1 t‖^2 :=
      integral_congr_ae (hu.mono fun t ht => congrArg (fun z : V => ‖z‖^2) ht)
    exact hI ▸ h.2

end DufetelleMath.Analysis
