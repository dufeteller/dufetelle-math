/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakConvexTimeEnergy
import Foundations.Analysis.IntegratedUpperEnergyBudget

/-! A weak parabolic energy estimate in terms of the initial pivot norm. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "Y" => (V →L[ℝ] ℝ)
local notation "τ" T => volume.restrict (Ioc (0 : ℝ) T)

/-- The upper Hilbert energy inequality for a weak time primitive. -/
theorem weakPivotEnergy_increment_le {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H) (u₀ : V)
    (u : Lp V 2 (volume : Measure ℝ)) (tr : ℝ → H) (htrC : Continuous tr)
    {w : ℝ → Y} (hw : MemLp w 2 volume) (mw : StronglyMeasurable w)
    (hp : ∀ᵐ t ∂τ T, hilbertPivotMass S (u t-u₀) = ∫ s in 0..t, w s)
    (htr : ∀ᵐ t ∂τ T, tr t = S (u t)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖tr t‖^2/2-‖tr 0‖^2/2 ≤ ∫ s in Ioc 0 t, w s (u s) := by
  refine weakConvexEnergy_increment_le_of_weakPrimitive hT S u₀ u tr htrC
    (fun x => ‖x‖^2/2) id ((continuous_norm.pow 2).div_const 2) continuous_id
    ?_ hw mw (Lp.memLp u) hp htr (htr.mono fun _ h => h.symm) t ht
  intro x y
  rw [id_eq,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm x y]
  linarith only [sq_nonneg ‖x-y‖,norm_sub_sq_real x y]

/-- A Gårding bound and a square-integrable forcing give control over the
pivot and the spatial energy using only the initial norm in the pivot. -/
theorem weakPivotEnergy_garding_budget {T κ k : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hk : 0 ≤ k)
    (S : V →L[ℝ] H) (u₀ : V) (u : Lp V 2 (volume : Measure ℝ))
    (tr : ℝ → H) (htrC : Continuous tr)
    {w f : ℝ → Y} (hw : MemLp w 2 volume) (mw : StronglyMeasurable w) (hf : MemLp f 2 (τ T))
    (hp : ∀ᵐ t ∂τ T, hilbertPivotMass S (u t-u₀) = ∫ s in 0..t, w s)
    (htr : ∀ᵐ t ∂τ T, tr t = S (u t))
    (hG : ∀ᵐ t ∂τ T, w t (u t)+κ*‖u t‖^2 ≤ f t (u t)+k/2*‖tr t‖^2) :
    let B := ‖tr 0‖^2/2+(∫ t in Ioc 0 T, ‖f t‖^2/(2*κ))
    (∀ t ∈ Icc 0 T, ‖tr t‖^2 ≤ 2*B*Real.exp (k*T)) ∧
      (∫ t in Ioc 0 T, ‖u t‖^2) ≤ (2/κ)*B*(1+k*T*Real.exp (k*T)) := by
  intro B
  let E (t : ℝ) := ‖tr t‖^2/2
  let D (t : ℝ) := κ/2*‖u t‖^2
  let F (t : ℝ) := ‖f t‖^2/(2*κ)
  let W (t : ℝ) := w t (u t)
  have iE := (htrC.norm.pow 2).div_const 2
  have iD : IntervalIntegrable D volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
    exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp
      (Lp.memLp u)).const_mul (κ/2) |>.mono_measure Measure.restrict_le_self
  have iF : IntervalIntegrable F volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).div_const _)
  have iW : Integrable W volume := by
    let L : V →L[ℝ] Y →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
    exact memLp_one_iff_integrable.mp (L.memLp_of_bilin 1 (Lp.memLp u) hw)
  have hB : 0 ≤ B := add_nonneg (by positivity) (integral_nonneg (fun _ => by positivity))
  have hD₀ : ∀ᵐ t ∂τ T, 0 ≤ D t := ae_of_all _ fun t => by dsimp only [D]; positivity
  have hBalance (t : ℝ) (ht : t ∈ Icc 0 T) : E t+(∫ s in 0..t, D s) ≤ B+k*(∫ s in 0..t, E s) := by
    have hsub : (τ t) ≤ (τ T) := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
    have hb : ∀ᵐ s ∂τ t, W s+D s ≤ F s+k*E s := by
      filter_upwards [ae_mono hsub hG] with s hs
      have hp := ((f s).le_opNorm (u s)).trans' (le_abs_self (f s (u s)))
      have hy : ‖f s‖*‖u s‖ ≤ D s+F s := by
        apply le_of_mul_le_mul_right _ (show 0 < 2*κ by positivity)
        dsimp only [D,F]
        field_simp [hκ.ne']
        nlinarith only [sq_nonneg (κ*‖u s‖-‖f s‖)]
      dsimp only [W,D,E,F] at *
      linarith only [hs,hp,hy]
    have hs : uIcc 0 t ⊆ uIcc 0 T := by
      simpa only [uIcc_of_le hT,uIcc_of_le ht.1] using Icc_subset_Icc_right ht.2
    have jD := iD.mono_set hs
    have jF := iF.mono_set hs
    have jE : IntervalIntegrable (fun s => k*E s) volume 0 t := (iE.intervalIntegrable 0 t).const_mul k
    have jW : IntervalIntegrable W volume 0 t := iW.intervalIntegrable
    have hm := intervalIntegral.integral_mono_ae_restrict ht.1 (jW.add jD) (jF.add jE)
      (by rwa [← restrict_Ioc_eq_restrict_Icc])
    rw [intervalIntegral.integral_add jW jD,intervalIntegral.integral_add jF jE] at hm
    have e : (∫ s in 0..t, k*E s) = k*(∫ s in 0..t, E s) := intervalIntegral.integral_const_mul k E
    rw [e] at hm
    have he := weakPivotEnergy_increment_le hT S u₀ u tr htrC hw mw hp htr t ht
    rw [← intervalIntegral.integral_of_le ht.1] at he
    have hfmono := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun s => by
      dsimp only [F]; positivity) iF
    rw [intervalIntegral.integral_of_le hT] at hfmono
    change E t-E 0 ≤ (∫ s in 0..t, W s) at he
    dsimp only [B]
    change E t+(∫ s in 0..t, D s) ≤ E 0+(∫ t in Ioc 0 T, F t)+k*(∫ s in 0..t, E s)
    linarith only [hm,he,hfmono]
  obtain ⟨hb₁,hb₂⟩ := dissipative_energy_bounds_of_integrated_upper hT hk hB E D iE
    (fun _ _ => by dsimp only [E]; positivity) hD₀ hBalance
  refine ⟨fun t ht => ?_,?_⟩
  · have h := hb₁ t ht
    dsimp only [E] at h
    linarith only [h]
  · rw [intervalIntegral.integral_of_le hT] at hb₂
    dsimp only [D] at hb₂
    rw [integral_const_mul] at hb₂
    rw [show (2/κ)*B*(1+k*T*Real.exp (k*T)) = B*(1+k*T*Real.exp (k*T))/(κ/2) by ring]
    exact (le_div_iff₀ (show 0 < κ/2 by positivity)).mpr (by simpa only [mul_comm] using hb₂)

end DufetelleMath.Analysis
