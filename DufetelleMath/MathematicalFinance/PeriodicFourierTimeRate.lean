/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicConformingSpaceTime
import DufetelleMath.MathematicalFinance.PeriodicFourierGraphTail
import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra
import Foundations.Analysis.TimeMeshApproximation
import Mathlib.Analysis.Real.Pi.Bounds

/-! The combined Fourier and time mesh approximation estimate. -/

open LSV MeasureTheory Set intervalIntegral
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private abbrev μ (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
private abbrev X (T : ℝ) (s : ℕ) := periodicHigherEnergyGraph 1 1 T s
private abbrev Y (T : ℝ) (s : ℕ) := Lp (H s) 2 (μ T)
private abbrev V (s N : ℕ) :=
  periodicSobolevFourierTrial (x := 1) (y := 1) zero_lt_one zero_lt_one (s+2) (periodicFrequencyBox N)
private abbrev P (s N : ℕ) := periodicSobolevFourierTruncation zero_lt_one zero_lt_one s (periodicFrequencyBox N)
private abbrev J (s : ℕ) := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
private abbrev Z (T : ℝ) (s N : ℕ) :=
  periodicHigherEnergyGraphFourierTruncation zero_lt_one zero_lt_one T s (periodicFrequencyBox N)

private abbrev chartNorm (s : ℕ) : ℝ :=
  ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := ↥(H s))
    (F := ↥(periodicSobolevHilbert 1 1 s)) (periodicSobolevHilbertEquiv 1 1 s).toContinuousLinearMap

private theorem chartNorm_nonneg (s : ℕ) : 0 ≤ chartNorm s :=
  ContinuousLinearMap.opNorm_nonneg (𝕜 := ℝ) (𝕜₂ := ℝ) (E := ↥(H s))
    (F := ↥(periodicSobolevHilbert 1 1 s)) (periodicSobolevHilbertEquiv 1 1 s).toContinuousLinearMap

private theorem lp_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ν : Measure ℝ} (A : E →L[ℝ] F) (B : F →L[ℝ] G) (u : Lp E 2 ν) :
    B.compLpL 2 ν (A.compLpL 2 ν u) = (B.comp A).compLpL 2 ν u := by
  apply Lp.ext
  filter_upwards [B.coeFn_compLpL (A.compLpL 2 ν u), A.coeFn_compLpL u,
    (B.comp A).coeFn_compLpL u] with t hB hA h
  rw [hB, hA, h]
  rfl

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem restricted_cutoff_rate {T : ℝ} {s N : ℕ} (q : Y T (s+2)) :
    (J s).compLpL 2 (μ T) ((P (s+2) N).compLpL 2 (μ T) q)
      = (P s N).compLpL 2 (μ T) ((J s).compLpL 2 (μ T) q) := by
  rw [lp_comp, lp_comp]
  rw [periodicSobolevFourierTruncation_commutes_restrict zero_lt_one zero_lt_one
    (Nat.le_add_right s 2) (periodicFrequencyBox N)]

private theorem averaged_projected_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (P : E →L[ℝ] E) (q : Lp E 2 (μ T)) :
    let a := Analysis.uniformTimeMesh hT n
    Analysis.timeMeshStepRate (μ := μ T) a (n+1) (fun j => P (Analysis.timeMeshCellAverage a q j))
      =ᵐ[μ T] Analysis.timeMeshAverageRate a (n+1) (P.compLpL 2 (μ T) q) := by
  intro a
  have ha : Monotone a := (Analysis.uniformTimeMesh_spec hT n).1
  have h₀ : a 0 = 0 := (Analysis.uniformTimeMesh_spec hT n).2.1
  have h₁ : a (n+1) = T := (Analysis.uniformTimeMesh_spec hT n).2.2
  have hp := P.coeFn_compLpL (p := 2) q
  rw [Analysis.uniformTimeMeshAverageRate_congr_ae hT n hp]
  filter_upwards [Analysis.timeMeshStepRate_ae_of_mem (μ := μ T) ha
    (fun j : Fin (n+1) => P (Analysis.timeMeshCellAverage a q j)),
    ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with t ht ht'
  have hc : t ∈ Ioc (a 0) (a (n+1)) := by rwa [h₀,h₁]
  obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc (n+1) a hc)
  let j : Fin (n+1) := ⟨i,Finset.mem_range.mp hi⟩
  rw [ht j hit, Analysis.uniformTimeMeshAverageRate_map hT n P q t,
    Analysis.timeMeshAverageRate_apply_of_mem ha j.isLt q hit]

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 170000 in
/-- The conforming interpolant integrates the uniform cell averages of the
projected high-order rate. Its weak rate is the Sobolev restriction of
that same step function. -/
theorem exists_periodicFourierTime_averageRate {T : ℝ} (hT : 0 ≤ T) (s N n : ℕ)
    (q : Y T (s+2)) :
    let qN := (P (s+2) N).compLpL 2 (μ T) q
    ∃ z : X T s, z ∈ periodicConformingFourierTimeSpace hT s N n ∧
      ∃ r : Y T (s+2),
        r =ᵐ[μ T] Analysis.timeMeshAverageRate (Analysis.uniformTimeMesh hT n) (n+1) qN ∧
        z.val.1 = Analysis.timePrimitiveLp 0 r ∧
        z.val.2 = (J s).compLpL 2 (μ T) r := by
  intro qN
  let _ : CompleteSpace (H (s+2)) := completeSpace_periodicSobolevHn 1 1 (s+2)
  let a := Analysis.uniformTimeMesh hT n
  let c (i : Fin (n+1)) : V s N :=
    ⟨P (s+2) N (Analysis.timeMeshCellAverage a q i),
      periodicSobolevFourierTruncation_mem_trial zero_lt_one zero_lt_one (s+2) (periodicFrequencyBox N) _⟩
  let z := periodicConformingFourierTimeMap hT s N n c
  let r := Analysis.timeMeshStepRate (μ := μ T) a (n+1) (fun i => (c i).val)
  have hr : r =ᵐ[μ T] Analysis.timeMeshAverageRate a (n+1) qN :=
    averaged_projected_rate (E := ↥(H (s+2))) hT n (P (s+2) N) q
  exact ⟨z, ⟨c,rfl⟩, r, hr, rfl, rfl⟩

set_option maxHeartbeats 4600000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- The error within the projected graph is first order in the time step,
with the high-order rate controlling the value and the second time
derivative controlling the rate. -/
theorem exists_periodicFourierTime_approximation_error {T : ℝ} (hT : 0 ≤ T) (s N n : ℕ)
    (v : X T s) (q : Y T (s+2)) (hq : (J s).compLpL 2 (μ T) q = v.val.2)
    (g : Y T s) (d₀ : H s)
    (hg : v.val.2 =ᵐ[μ T] fun t => d₀ + ∫ r in (0 : ℝ)..t, g r ∂μ T) :
    ∃ w : X T s, w ∈ periodicConformingFourierTimeSpace hT s N n ∧
      ‖Z T s N v - w‖ ≤ T/((n : ℝ)+1) *
        max (chartNorm (s+2) * ‖q‖)
          (chartNorm s * ‖g‖) := by
  let _ : CompleteSpace (H (s+2)) := completeSpace_periodicSobolevHn 1 1 (s+2)
  let _ : CompleteSpace (H s) := completeSpace_periodicSobolevHn 1 1 s
  let _ : CompleteSpace ↥(periodicSobolevHilbert 1 1 (s+2)) := completeSpace_periodicSobolevHilbert 1 1 (s+2)
  let _ : CompleteSpace ↥(periodicSobolevHilbert 1 1 s) := completeSpace_periodicSobolevHilbert 1 1 s
  let qN := (P (s+2) N).compLpL 2 (μ T) q
  let gN := (P s N).compLpL 2 (μ T) g
  let vN := Z T s N v
  have hex := exists_periodicFourierTime_averageRate (T := T) hT s N n q
  obtain ⟨w, hw, r, hr, hw₁, hw₂⟩ := hex
  have eQ : (J s).compLpL 2 (μ T) qN = vN.val.2 := by
    rw [restricted_cutoff_rate, hq]
    rfl
  have eV : Analysis.timePrimitiveLp 0 qN = vN.val.1 :=
    Analysis.timePrimitiveLp_eq_of_zeroTraceGraph_rate (J s)
      (periodicSobolevHnRestrict_injective zero_lt_one zero_lt_one (Nat.le_add_right s 2)) 0 vN qN eQ
  have eRate : vN.val.2 =ᵐ[μ T] fun t => P s N d₀ + ∫ r in (0 : ℝ)..t, gN r ∂μ T := by
    change ((P s N).compLpL 2 (μ T) v.val.2) =ᵐ[μ T] _
    filter_upwards [(P s N).coeFn_compLpL v.val.2, hg] with t ht ht'
    rw [ht,ht',map_add]
    congr 1
    rw [← (P s N).intervalIntegral_comp_comm ((Lp.memLp g).integrable (by norm_num)).intervalIntegrable]
    exact intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae ((P s N).coeFn_compLpL g).symm)
  have eStep : w.val.2 =ᵐ[μ T] Analysis.timeMeshAverageRate (Analysis.uniformTimeMesh hT n) (n+1) vN.val.2 := by
    rw [hw₂, ← eQ]
    exact Analysis.uniformTimeMeshAverageRate_compLpL hT n (J s) qN r hr
  have contract (k : ℕ) (f : Y T k) : ‖(P k N).compLpL 2 (μ T) f‖ ≤ ‖f‖ := by
    have ho := (P k N).norm_compLpL_le (p := 2) (μ := μ T)
    simpa only [one_mul] using ((P k N).compLpL 2 (μ T)).le_of_opNorm_le
      (ho.trans (norm_periodicSobolevFourierTruncation_le zero_lt_one zero_lt_one k (periodicFrequencyBox N))) f
  have hb₁ := Analysis.norm_timePrimitiveLp_sub_timeMeshAverageRate_le_of_chart hT n
    (periodicSobolevHilbertEquiv 1 1 (s+2)) (norm_periodicSobolevHilbertEquiv_symm_le 1 1 (s+2)) qN r hr
  have hb₂ := Analysis.norm_timeMeshAverageRate_error_le_of_chart hT n
    (periodicSobolevHilbertEquiv 1 1 s) (norm_periodicSobolevHilbertEquiv_symm_le 1 1 s)
    (P s N d₀) gN vN.val.2 w.val.2 eRate eStep
  refine ⟨w, hw, ?_⟩
  change max ‖vN.val.1 - w.val.1‖ ‖vN.val.2 - w.val.2‖ ≤ _
  rw [max_le_iff, ← eV, hw₁]
  have hk : 0 ≤ T/((n : ℝ)+1) := by positivity
  exact ⟨hb₁.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (contract (s+2) q) (chartNorm_nonneg (s+2))).trans (le_max_left _ _)) hk),
    hb₂.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (contract s g) (chartNorm_nonneg s)).trans (le_max_right _ _)) hk)⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The conforming trial space realizes both the spectral tail bound and
the first-order time mesh bound in the original parabolic graph norm. -/
theorem exists_periodicFourierTime_spatial_temporal_error {T : ℝ} (hT : 0 ≤ T) (s N n j : ℕ)
    (u : X T (s+j))
    (q : Y T (s+2)) (g : Y T s) (d₀ : H s) :
    let v := periodicHigherEnergyGraphRestrict 1 1 T (Nat.le_add_right s j) u
    (J s).compLpL 2 (μ T) q = v.val.2 →
    (v.val.2 =ᵐ[μ T] fun t => d₀ + ∫ r in (0 : ℝ)..t, g r ∂μ T) →
    ∃ w : X T s, w ∈ periodicConformingFourierTimeSpace hT s N n ∧
      ‖v-w‖ ≤ (1 + (2*Real.pi*N)^2)^(-(j : ℝ)/2) * Real.sqrt ((3 : ℝ)^(s+j+3)) * ‖u‖ +
        T/((n : ℝ)+1) *
          max (chartNorm (s+2) * ‖q‖)
            (chartNorm s * ‖g‖) := by
  intro v hq hg
  obtain ⟨w, hw, ht⟩ := exists_periodicFourierTime_approximation_error hT s N n v q hq g d₀ hg
  have hs := norm_periodicHigherEnergyGraphFourierBox_restrict_sub_le N j u
  exact ⟨w,hw,(norm_sub_le_norm_sub_add_norm_sub _ (Z T s N v) _).trans (add_le_add hs ht)⟩

private theorem unit_periodic_spectral_factor_le_inverse_pow (N j : ℕ) (hN : 1 ≤ N) :
    (1 + (2*Real.pi*N)^2)^(-(j : ℝ)/2) ≤ ((N : ℝ)^j)⁻¹ := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hB : (N : ℝ) ^ 2 ≤ 1 + (2*Real.pi*N)^2 := by
    have hC : (N : ℝ) ≤ 2*Real.pi*N := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ hNp.le
    exact ((sq_le_sq₀ hNp.le (hNp.le.trans hC)).mpr hC).trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ ((N : ℝ)^2)^(-(j : ℝ)/2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hB (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg j)) (by norm_num))
    _ = ((N : ℝ)^j)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]
      rw [show (↑(2 : ℕ) : ℝ) * (-(j : ℝ)/2) = -(j : ℝ) by push_cast; ring]
      rw [Real.rpow_neg hNp.le, Real.rpow_natCast]


set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- For an integer gain of spatial regularity, the actual conforming
candidate has the rate `N⁻ʲ + k` in the parabolic graph. -/
theorem exists_periodicFourierTime_trial_rate {T : ℝ} (hT : 0 ≤ T) (s j : ℕ)
    (u : X T (s+j)) (q : Y T (s+2)) (g : Y T s) (d₀ : H s) :
    let v := periodicHigherEnergyGraphRestrict 1 1 T (Nat.le_add_right s j) u
    (J s).compLpL 2 (μ T) q = v.val.2 →
    (v.val.2 =ᵐ[μ T] fun t => d₀ + ∫ x in (0 : ℝ)..t, g x ∂μ T) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ, 1 ≤ N →
      ∃ w : X T s, w ∈ periodicConformingFourierTimeSpace hT s N n ∧
        ‖v-w‖ ≤ C * (((N : ℝ)^j)⁻¹ + T/((n : ℝ)+1)) := by
  intro v hq hg
  let cS := Real.sqrt ((3 : ℝ)^(s+j+3)) * ‖u‖
  let cT := max (chartNorm (s+2) * ‖q‖) (chartNorm s * ‖g‖)
  have hcS : 0 ≤ cS := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
  refine ⟨max cS cT, hcS.trans (le_max_left _ _), fun N n hN => ?_⟩
  have hex := @exists_periodicFourierTime_spatial_temporal_error T hT s N n j u q g d₀ hq hg
  obtain ⟨w,hw,herr⟩ := hex
  refine ⟨w,hw, herr.trans ?_⟩
  have hs : (1 + (2*Real.pi*N)^2)^(-(j : ℝ)/2) * cS ≤ ((N : ℝ)^j)⁻¹ * max cS cT :=
    (mul_le_mul_of_nonneg_right (unit_periodic_spectral_factor_le_inverse_pow N j hN) hcS).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  have ht : T/((n : ℝ)+1) * cT ≤ T/((n : ℝ)+1) * max cS cT :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  exact (add_le_add (by simpa only [cS,mul_assoc] using hs) ht).trans_eq (by ring)

end
end DufetelleMath.MathematicalFinance
