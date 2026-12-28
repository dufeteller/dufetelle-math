/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Connected.Clopen

/-! The operator-norm method of continuity with a uniform a priori estimate. -/

open Set
open scoped NNReal

namespace DufetelleMath.Analysis

/-- A bijective bounded linear map between Banach spaces has a bounded inverse. -/
theorem isInvertible_of_bijective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (B : E →L[ℝ] F) (hb : Function.Bijective B) : B.IsInvertible := by
  have hker : B.ker = ⊥ := LinearMap.ker_eq_bot.mpr hb.1
  have hrange : B.range = ⊤ := LinearMap.range_eq_top.mpr hb.2
  exact ⟨ContinuousLinearEquiv.ofBijective B hker hrange, ContinuousLinearEquiv.coe_ofBijective B hker hrange⟩

/-- Along a continuous family on a preconnected parameter space, a uniform lower
bound and one invertible operator imply invertibility at every parameter. -/
theorem isInvertible_of_uniform_bound {𝕜 E F P : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [TopologicalSpace P] [PreconnectedSpace P]
    (A : P → E →L[𝕜] F) (hA : Continuous A) (C : ℝ≥0)
    (hbound : ∀ p x, ‖x‖ ≤ (C : ℝ) * ‖A p x‖)
    {p₀ : P} (h₀ : (A p₀).IsInvertible) (p : P) : (A p).IsInvertible := by
  let S : Set P := {p | (A p).IsInvertible}
  have hopen : IsOpen S := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hA
  have hclosed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro t ht
    have hlower : AntilipschitzWith C (A t) := AntilipschitzWith.of_le_mul_dist fun x y => by
      simpa only [dist_eq_norm, map_sub] using hbound t (x - y)
    have hrange := hlower.isClosed_range (A t).uniformContinuous
    have hsurj : Function.Surjective (A t) := by
      intro f
      suffices f ∈ closure (range (A t)) by rwa [hrange.closure_eq] at this
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      let K : ℝ := (C : ℝ) * ‖f‖
      have hK : 0 ≤ K := mul_nonneg C.coe_nonneg (norm_nonneg _)
      have hK1 : 0 < K + 1 := by linarith
      obtain ⟨s, hs, hsS⟩ := mem_closure_iff_nhds.mp ht _
        (hA.continuousAt (Metric.ball_mem_nhds (A t) (div_pos hε hK1)))
      have hnorm : ‖A s - A t‖ < ε / (K + 1) := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hsInv : (A s).IsInvertible := hsS
      obtain ⟨u, hu⟩ := hsInv.surjective f
      have huK : ‖u‖ ≤ K := by simpa only [hu] using hbound s u
      refine ⟨A t u, mem_range_self u, ?_⟩
      rw [dist_eq_norm, ← hu]
      calc
        ‖A s u - A t u‖ ≤ ‖A s - A t‖ * ‖u‖ := (A s - A t).le_opNorm u
        _ ≤ ‖A s - A t‖ * (K + 1) := by
          exact mul_le_mul_of_nonneg_left (huK.trans (by linarith)) (norm_nonneg _)
        _ < ε := (lt_div_iff₀ hK1).mp hnorm
    exact ⟨ContinuousLinearEquiv.ofBijective (A t)
      (LinearMap.ker_eq_bot.mpr hlower.injective) (LinearMap.range_eq_top.mpr hsurj), rfl⟩
  have hS : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨p₀, h₀⟩
  show p ∈ S
  rw [hS]
  trivial

/-- The inverse at every point of the family respects the same a priori bound. -/
theorem norm_inverse_le_of_uniform_bound {𝕜 E F P : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [TopologicalSpace P] [PreconnectedSpace P]
    (A : P → E →L[𝕜] F) (hA : Continuous A) (C : ℝ≥0)
    (hbound : ∀ p x, ‖x‖ ≤ (C : ℝ) * ‖A p x‖)
    {p₀ : P} (h₀ : (A p₀).IsInvertible) (p : P) : ‖(A p).inverse‖ ≤ (C : ℝ) := by
  have hinv := isInvertible_of_uniform_bound A hA C hbound h₀ p
  exact (A p).inverse.opNorm_le_bound C.coe_nonneg fun y => by
    simpa only [hinv.self_apply_inverse] using hbound p ((A p).inverse y)

/-- An intertwining pair of marginal maps reduces bijectivity to the projected
operator and the zero-marginal operator. The domain marginal admits a lift. -/
theorem bijective_of_marginal_and_kernel {R E E₀ F F₀ : Type*} [Ring R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [AddCommGroup E₀] [Module R E₀] [AddCommGroup F₀] [Module R F₀]
    (A : E →ₗ[R] F) (P : E →ₗ[R] E₀) (Q : F →ₗ[R] F₀) (B : E₀ →ₗ[R] F₀)
    (hcomm : ∀ u, Q (A u) = B (P u)) (hlift : Function.Surjective P)
    (hB : Function.Bijective B)
    (hzero : ∀ g, Q g = 0 → ∃! u, P u = 0 ∧ A u = g) : Function.Bijective A := by
  constructor
  · intro u v huv
    have hP : P u = P v := hB.1 (by rw [← hcomm u, ← hcomm v, huv])
    obtain ⟨w, -, huniq⟩ := hzero 0 (map_zero Q)
    have heq : u - v = 0 := (huniq (u - v) (by simp [map_sub, hP, huv])).trans
      (huniq 0 (by simp)).symm
    exact sub_eq_zero.mp heq
  · intro f
    obtain ⟨l, hl⟩ := hB.2 (Q f)
    obtain ⟨lift, hlift'⟩ := hlift l
    have hg : Q (f - A lift) = 0 := by rw [map_sub, hcomm, hlift', hl, sub_self]
    obtain ⟨u, ⟨_, hu⟩, _⟩ := hzero _ hg
    refine ⟨lift + u, ?_⟩
    rw [map_add, hu]
    abel

/-- The two estimates combine with the operator norms of the projection and lift.
For contractive projection and lift this gives the bound in the V13 appendix. -/
theorem norm_le_of_marginal_and_kernel {𝕜 E E₀ F F₀ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : E →L[𝕜] F) (P : E →L[𝕜] E₀) (Q : F →L[𝕜] F₀) (B : E₀ →L[𝕜] F₀)
    (lift : E₀ →L[𝕜] E) (hcomm : ∀ u, Q (A u) = B (P u)) (hlift : ∀ l, P (lift l) = l)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hB : ∀ l, ‖l‖ ≤ C * ‖B l‖) (hzero : ∀ u, P u = 0 → ‖u‖ ≤ D * ‖A u‖) (u : E) :
    ‖u‖ ≤ (‖lift‖ * C * ‖Q‖ + D * (1 + ‖A‖ * (‖lift‖ * C * ‖Q‖))) * ‖A u‖ := by
  let v := lift (P u)
  let c := ‖lift‖ * C * ‖Q‖
  have hP : ‖P u‖ ≤ (C * ‖Q‖) * ‖A u‖ := by
    rw [mul_assoc]
    have hb := hB (P u)
    rw [← hcomm u] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Q.le_opNorm (A u)) hC)
  have hv : ‖v‖ ≤ c * ‖A u‖ := by
    exact (lift.le_opNorm (P u)).trans (by
      simpa only [c, mul_assoc] using mul_le_mul_of_nonneg_left hP (norm_nonneg lift))
  have hp0 : P (u - v) = 0 := by simp [v, hlift]
  have hsplit : v + (u - v) = u := by abel
  calc
    ‖u‖ = ‖v + (u - v)‖ := congrArg norm hsplit.symm
    _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
    _ ≤ ‖v‖ + D * (‖A u‖ + ‖A‖ * ‖v‖) := by
      apply add_le_add_right _
      refine (hzero (u - v) hp0).trans (mul_le_mul_of_nonneg_left ?_ hD)
      rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add_right (A.le_opNorm v) _)
    _ ≤ c * ‖A u‖ + D * (‖A u‖ + ‖A‖ * (c * ‖A u‖)) :=
      add_le_add hv (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hv (norm_nonneg A)) _) hD)
    _ = _ := by dsimp [c]; ring

end DufetelleMath.Analysis
