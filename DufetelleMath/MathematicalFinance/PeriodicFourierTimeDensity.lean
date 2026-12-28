/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicConformingSpaceTime
import DufetelleMath.MathematicalFinance.PeriodicFourierTrialLift
import Foundations.Analysis.TimeMeshApproximation

/-! Density of the conforming time trials after any fixed spatial cutoff. -/

open LSV MeasureTheory Set Filter
open scoped Topology ENNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private abbrev μ (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
private abbrev X (T : ℝ) (s : ℕ) := periodicHigherEnergyGraph 1 1 T s
private abbrev Y (T : ℝ) (s : ℕ) := Lp (H s) 2 (μ T)
private abbrev V (s N : ℕ) :=
  periodicSobolevFourierTrial (x := 1) (y := 1) zero_lt_one zero_lt_one s (periodicFrequencyBox N)
private abbrev P (s N : ℕ) := periodicSobolevFourierTruncation zero_lt_one zero_lt_one s (periodicFrequencyBox N)
private abbrev J (s : ℕ) := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
private abbrev Z (T : ℝ) (s N : ℕ) :=
  periodicHigherEnergyGraphFourierTruncation zero_lt_one zero_lt_one T s (periodicFrequencyBox N)

private theorem sampleRate_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (B : E →L[ℝ] F) (f : Fin (n+1) → E) :
    B.compLpL 2 (μ T) (Analysis.timeMeshStepRate (μ := μ T) (Analysis.uniformTimeMesh hT n) (n+1) f) =
      Analysis.timeMeshStepRate (μ := μ T) (Analysis.uniformTimeMesh hT n) (n+1) (fun j => B (f j)) := by
  let a := Analysis.uniformTimeMesh hT n
  have ha : Monotone a := (Analysis.uniformTimeMesh_spec hT n).1
  have h₀ : a 0 = 0 := (Analysis.uniformTimeMesh_spec hT n).2.1
  have h₁ : a (n+1) = T := (Analysis.uniformTimeMesh_spec hT n).2.2
  let r := Analysis.timeMeshStepRate (μ := μ T) a (n+1) f
  apply Lp.ext
  filter_upwards [B.coeFn_compLpL (p := 2) r,
    Analysis.timeMeshStepRate_ae_of_mem (μ := μ T) ha f,
    Analysis.timeMeshStepRate_ae_of_mem (μ := μ T) ha (fun j => B (f j)),
    ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with t hB hE hF ht
  have hc : t ∈ Ioc (a 0) (a (n+1)) := by rwa [h₀,h₁]
  obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc (n+1) a hc)
  let j : Fin (n+1) := ⟨i, Finset.mem_range.mp hi⟩
  change (B.compLpL 2 (μ T) r) t = _
  rw [hB, hE j hit, hF j hit]

private theorem sampleRate_map_dist_lt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (hT : 0 ≤ T)
    (G : Lp E 2 (μ T) →L[ℝ] F) (q : Lp E 2 (μ T)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ c : Fin (n+1) → E,
      dist (G (Analysis.timeMeshStepRate (μ := μ T) (Analysis.uniformTimeMesh hT n) (n+1) c))
        (G q) < ε := by
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp G.continuous.continuousAt ε hε
  filter_upwards [Analysis.eventually_exists_timeMeshStepRate_dist_lt hT q hδ] with n hn
  obtain ⟨c,hc⟩ := hn
  exact ⟨c,hclose hc⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- At any fixed frequency box, states in its range can be approximated
arbitrarily closely by conforming affine-time trajectories. -/
theorem eventually_exists_periodicConformingFourierTimeSpace_dist_lt_cutoff
    {T : ℝ} (hT : 0 ≤ T) (s N : ℕ) (u : X T s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ w : X T s, w ∈ periodicConformingFourierTimeSpace hT s N n ∧
      dist w (Z T s N u) < ε := by
  let E := ↥(V (s+2) N)
  let F := ↥(V s N)
  let A : E ≃L[ℝ] F := periodicSobolevFourierTrialRestrictEquiv zero_lt_one zero_lt_one
    (Nat.le_add_right s 2) (periodicFrequencyBox N)
  let D : H s →L[ℝ] F := (P s N).codRestrict _
    (periodicSobolevFourierTruncation_mem_trial zero_lt_one zero_lt_one s (periodicFrequencyBox N))
  let B : E →L[ℝ] H (s+2) := (V (s+2) N).subtypeL
  let K : H s →L[ℝ] E := A.symm.toContinuousLinearMap.comp D
  let q : Lp E 2 (μ T) := ContinuousLinearMap.compLpL (𝕜 := ℝ) (𝕜' := ℝ)
    (E := ↥(H s)) (F := E) 2 (μ T) K u.val.2
  let B₂ := ContinuousLinearMap.compLpL (𝕜 := ℝ) (𝕜' := ℝ)
    (E := E) (F := ↥(H (s+2))) 2 (μ T) B
  let _ : CompleteSpace (H (s+2)) := completeSpace_periodicSobolevHn 1 1 (s+2)
  let _ : CompleteSpace (H s) := completeSpace_periodicSobolevHn 1 1 s
  let G := (Analysis.zeroTraceGraphOfRate (μ := μ T) (J s) 0).comp B₂
  let z := Z T s N u
  have hK (v : H s) : J s (B (K v)) = P s N v := by
    have h := periodicSobolevFourierTrialRestrictEquiv_apply zero_lt_one zero_lt_one
      (Nat.le_add_right s 2) (periodicFrequencyBox N) (K v)
    change (A (K v)).val = _ at h
    rw [show A (K v) = D v from A.apply_symm_apply (D v)] at h
    exact h.symm
  have eqRate : (J s).compLpL 2 (μ T) (B₂ q) = z.val.2 := by
    apply Lp.ext
    change (J s).compLpL 2 (μ T) (B₂ q) =ᵐ[μ T] (P s N).compLpL 2 (μ T) u.val.2
    filter_upwards [(J s).coeFn_compLpL (B₂ q), ContinuousLinearMap.coeFn_compLpL (𝕜 := ℝ) (𝕜' := ℝ) (E := E) (F := ↥(H (s+2))) (p := 2) B q,
      ContinuousLinearMap.coeFn_compLpL (𝕜 := ℝ) (𝕜' := ℝ) (E := ↥(H s)) (F := E) (p := 2) K u.val.2, (P s N).coeFn_compLpL u.val.2] with t hJ hB hK' hP
    change (B₂ q) t = B (q t) at hB
    change q t = K (u.val.2 t) at hK'
    rw [hJ,hB,hK',hP,hK]
  have eqVal : Analysis.timePrimitiveLp 0 (B₂ q) = z.val.1 :=
    Analysis.timePrimitiveLp_eq_of_zeroTraceGraph_rate (J s)
      (periodicSobolevHnRestrict_injective zero_lt_one zero_lt_one (Nat.le_add_right s 2)) 0 z (B₂ q) eqRate
  have hz : G q = z := Subtype.ext (Prod.ext eqVal eqRate)
  have hApprox := sampleRate_map_dist_lt (E := E) (F := ↥(X T s)) hT G q hε
  filter_upwards [hApprox] with n hn
  obtain ⟨c, hc⟩ := hn
  let r := Analysis.timeMeshStepRate (μ := μ T) (Analysis.uniformTimeMesh hT n) (n+1) c
  have he : G r = periodicConformingFourierTimeMap hT s N n c := by
    have h := sampleRate_map hT n B c
    change B₂ r = _ at h
    change Analysis.zeroTraceGraphOfRate (μ := μ T) (J s) 0 (B₂ r) = _
    rw [h]
    rfl
  have hdist : dist (G r) z < ε := by
    rw [← hz]
    exact hc
  exact ⟨G r, ⟨c,he.symm⟩, hdist⟩

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The conforming trajectories remain admissible when more spatial
Fourier modes are included on the same time mesh. -/
theorem periodicConformingFourierTimeSpace_mono {T : ℝ} (hT : 0 ≤ T) (s n : ℕ)
    {N M : ℕ} (hNM : N ≤ M) :
    periodicConformingFourierTimeSpace hT s N n ≤ periodicConformingFourierTimeSpace hT s M n := by
  have hbox : periodicFrequencyBox N ⊆ periodicFrequencyBox M := by
    intro i hi
    obtain ⟨hx,hy⟩ := mem_periodicFrequencyBox.mp hi
    exact mem_periodicFrequencyBox.mpr ⟨hx.trans hNM,hy.trans hNM⟩
  let I := Submodule.inclusion (periodicSobolevFourierTrial_mono zero_lt_one zero_lt_one (s+2) hbox)
  rintro w ⟨c,rfl⟩
  exact ⟨fun j => I (c j), rfl⟩

private theorem density_of_refined_cutoffs {E : Type*} [PseudoMetricSpace E]
    (u : E) (z : ℕ → E) (W : ℕ → ℕ → Set E)
    (hmono : ∀ {N M} (n : ℕ), N ≤ M → W N n ⊆ W M n)
    (hs : Tendsto z atTop (𝓝 u))
    (ht : ∀ N (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∃ w ∈ W N n, dist w (z N) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ n₀ : ℕ, ∀ N ≥ N₀, ∀ n ≥ n₀, ∃ w ∈ W N n, dist w u < ε := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hs (ε/2) (by positivity)
  have hz := hN₀ N₀ le_rfl
  obtain ⟨n₀,hfine⟩ := eventually_atTop.mp (ht N₀ (ε/2) (by positivity))
  refine ⟨N₀,n₀,fun N hN n hn => ?_⟩
  obtain ⟨w, hw, hdist⟩ := hfine n hn
  exact ⟨w, hmono n hN hw, (dist_triangle _ (z N₀) _).trans_lt
    ((add_lt_add hdist hz).trans_eq (by ring))⟩

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Each trajectory can be approximated in the original parabolic graph
by every sufficiently large frequency cutoff and every sufficiently fine time mesh. -/
theorem exists_periodicConformingFourierTimeSpace_dist_lt {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (u : X T s) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ n₀ : ℕ, ∀ N ≥ N₀, ∀ n ≥ n₀, ∃ w : X T s,
      w ∈ periodicConformingFourierTimeSpace hT s N n ∧ dist w u < ε := by
  let W (N n : ℕ) : Set ↥(X T s) := periodicConformingFourierTimeSpace hT s N n
  let z (N : ℕ) : X T s := Z T s N u
  have hmono (N M n : ℕ) (h : N ≤ M) : W N n ⊆ W M n :=
    periodicConformingFourierTimeSpace_mono hT s n h
  have hS : Tendsto z atTop (𝓝 u) :=
    tendsto_periodicHigherEnergyGraphFourierBox zero_lt_one zero_lt_one T s u
  have hT' (N : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∃ w ∈ W N n, dist w (z N) < δ :=
    eventually_exists_periodicConformingFourierTimeSpace_dist_lt_cutoff hT s N u hδ
  exact density_of_refined_cutoffs (E := ↥(X T s)) u z W (fun {N M} => hmono N M) hS hT' hε

end
end DufetelleMath.MathematicalFinance
