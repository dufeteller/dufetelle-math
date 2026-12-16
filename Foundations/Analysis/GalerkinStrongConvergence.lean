import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-! Consistency and weak limits for projected primal and dual equations. -/

open Filter InnerProductSpace Metric Set
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The error of a projected linear solve is bounded by the approximation
error of the exact solution and the stability constant of the projected
operator. This applies separately to the adjoint operator. -/
theorem norm_galerkin_sub_le
    (A P : H →L[ℝ] H) {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (hPP : ∀ x, P (P x) = P x)
    (hInv : ∀ v, P v = v → ‖v‖ ≤ B*‖P (A v)‖)
    {x y : H} (hy : P y = y) (hEq : P (A y) = P (A x)) :
    ‖y-x‖ ≤ (1+B*‖A‖)*‖P x-x‖ := by
  have hFix : P (y-P x) = y-P x := by rw [map_sub,hy,hPP]
  have hCompare : P (A (y-P x)) = P (A (x-P x)) := by simp only [map_sub,hEq]
  have hErr : ‖y-P x‖ ≤ B*(‖A‖*‖P x-x‖) := by
    refine (hInv _ hFix).trans ?_
    rw [hCompare]
    apply mul_le_mul_of_nonneg_left _ hB
    exact (hP _).trans (by rw [norm_sub_rev]; exact A.le_opNorm _)
  calc
    ‖y-x‖ = ‖(y-P x)+(P x-x)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖y-P x‖+‖P x-x‖ := norm_add_le _ _
    _ ≤ B*(‖A‖*‖P x-x‖)+‖P x-x‖ := add_le_add_left hErr ‖P x-x‖
    _ = _ := by ring

/-- Uniform stability and strong consistency imply convergence of projected
solutions, including solutions of the projected adjoint equations. -/
theorem tendsto_galerkin_of_uniform_inverse (A : H →L[ℝ] H)
    (P : ℕ → H →L[ℝ] H) {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (hPP : ∀ n x, P n (P n x) = P n x)
    (hInv : ∀ n v, P n v = v → ‖v‖ ≤ B*‖P n (A v)‖)
    (x : H) (y : ℕ → H) (hy : ∀ n, P n (y n) = y n)
    (hEq : ∀ n, P n (A (y n)) = P n (A x))
    (hConv : Tendsto (fun n => P n x) atTop (𝓝 x)) :
    Tendsto y atTop (𝓝 x) := by
  have hConvN : Tendsto (fun n => ‖P n x-x‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hConv.sub_const x).norm
  have hBall : Tendsto (fun n => (1+B*‖A‖)*‖P n x-x‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hConvN.const_mul (1+B*‖A‖)
  have hyN : Tendsto (fun n => ‖y n-x‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_galerkin_sub_le A (P n) hB
      (hP n) (hPP n) (hInv n) (hy n) (hEq n)) hBall
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hyN

/-- A family of contractive projections which converges on a dense class
converges strongly everywhere. -/
theorem tendsto_contracting_projection_of_dense (P : ℕ → H →L[ℝ] H) {D : Set H}
    (hD : Dense D)
    (hP : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (hC : ∀ x ∈ D, Tendsto (fun n => P n x) atTop (𝓝 x)) (x : H) :
    Tendsto (fun n => P n x) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨z,hz,hxz⟩ := hD.exists_dist_lt x (show 0 < ε/3 by positivity)
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.1 (hC z hz)) (ε/3) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have hPdist : dist (P n x) (P n z) ≤ dist x z := by
    simpa only [dist_eq_norm,map_sub] using hP n (x-z)
  calc
    _ ≤ dist (P n x) (P n z)+dist (P n z) x := dist_triangle _ _ _
    _ ≤ dist x z+(dist (P n z) z+dist z x) := add_le_add hPdist (dist_triangle _ _ _)
    _ < ε := by rw [dist_comm z x]; linarith only [hxz,hN n hn]

/-- Orthogonal compression acts on adjoints by the same projection on each
side. This gives the projected adjoint equation on the fixed subspace. -/
theorem adjoint_galerkin_compression_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A P : E →L[ℝ] E) (hP : P.adjoint = P) {x : E} (hx : P x = x) :
    (P.comp (A.comp P)).adjoint x = P (A.adjoint x) := by
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,hP]
  simp only [ContinuousLinearMap.comp_apply,hx]

/-- Recalibration on the displaced grid adds a consistency term for the
moving operator and a residual for the moving right-hand side. -/
theorem norm_galerkin_moving_sub_le
    (A P : H →L[ℝ] H) {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (hPP : ∀ x, P (P x) = P x)
    (hInv : ∀ v, P v = v → ‖v‖ ≤ B*‖P (A v)‖)
    {x y b : H} (hy : P y = y) (hEq : P (A y) = P b) :
    ‖y-x‖ ≤ (1+B*‖A‖)*‖P x-x‖+B*‖b-A x‖ := by
  have hFix : P (y-P x) = y-P x := by rw [map_sub,hy,hPP]
  have hCompare : P (A (y-P x)) = P ((b-A x)+A (x-P x)) := by
    simp only [map_sub,map_add]
    rw [hEq]
    abel
  have hErr : ‖y-P x‖ ≤ B*(‖b-A x‖+‖A‖*‖P x-x‖) := by
    refine (hInv _ hFix).trans ?_
    rw [hCompare]
    apply mul_le_mul_of_nonneg_left _ hB
    refine (hP _).trans ((norm_add_le _ _).trans (add_le_add_right ?_ _))
    rw [norm_sub_rev]
    exact A.le_opNorm _
  calc
    ‖y-x‖ = ‖(y-P x)+(P x-x)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖y-P x‖+‖P x-x‖ := norm_add_le _ _
    _ ≤ B*(‖b-A x‖+‖A‖*‖P x-x‖)+‖P x-x‖ := add_le_add_left hErr _
    _ = _ := by ring

/-- Weak convergence of adjoint densities comes from convergence of the
primal directions plus the convergence of payoff functionals on each
fixed direction. -/
theorem tendsto_payoff_of_converging_directions
    (l : ℕ → H →L[ℝ] ℝ) (l₀ : H →L[ℝ] ℝ) {C : ℝ}
    (hBound : ∀ n, ‖l n‖ ≤ C) (y : ℕ → H) (x : H)
    (hy : Tendsto y atTop (𝓝 x)) (hPoint : Tendsto (fun n => l n x) atTop (𝓝 (l₀ x))) :
    Tendsto (fun n => l n (y n)) atTop (𝓝 (l₀ x)) := by
  have hDiff : Tendsto (fun n => ‖y n-x‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hy.sub_const x).norm
  have hNorm : Tendsto (fun n => ‖l n (y n-x)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (l n).le_of_opNorm_le (hBound n) _)
    simpa only [mul_zero] using hDiff.const_mul C
  have hZ := (tendsto_zero_iff_norm_tendsto_zero).2 hNorm
  simpa only [map_sub,sub_add_cancel,zero_add] using hZ.add hPoint

section WeakLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- A bounded sequence in a separable real Hilbert space has a weakly
convergent subsequence with the same bound. -/
theorem exists_subseq_weak_of_norm_le (u : ℕ → H) {R : ℝ} (hR : ∀ n, ‖u n‖ ≤ R) :
    ∃ x : H, ‖x‖ ≤ R ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ f : H →L[ℝ] ℝ, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x)) := by
  let w (n : ℕ) : WeakDual ℝ H := StrongDual.toWeakDual (toDual ℝ H (u n))
  let s : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) R
  have hs : IsSeqCompact s := WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := H) 0 R
  have hmem (n : ℕ) : w n ∈ s := by
    change dist (WeakDual.toStrongDual (StrongDual.toWeakDual (toDual ℝ H (u n)))) 0 ≤ R
    rw [StrongDual.toStrongDual_toWeakDual, dist_zero_right, (toDual ℝ H).norm_map]
    exact hR n
  obtain ⟨v, hv, φ, hφ, hlim⟩ := hs.subseq_of_frequently_in
    (Frequently.of_forall hmem)
  let x := (toDual ℝ H).symm (WeakDual.toStrongDual v)
  refine ⟨x, ?_, φ, hφ, fun f => ?_⟩
  · rw [(toDual ℝ H).symm.norm_map]
    exact (mem_closedBall_zero_iff.mp hv)
  · let y := (toDual ℝ H).symm f
    have h := (WeakDual.eval_continuous y).continuousAt.tendsto.comp hlim
    have hreal (z : H) : ⟪z, y⟫_ℝ = f z := by
      rw [real_inner_comm]
      exact toDual_symm_apply
    have hfx : v y = f x := calc
      v y = ⟪x, y⟫_ℝ := by
        change WeakDual.toStrongDual v y = ⟪(toDual ℝ H).symm (WeakDual.toStrongDual v), y⟫_ℝ
        exact toDual_symm_apply.symm
      _ = f x := hreal x
    change Tendsto (fun n => StrongDual.toWeakDual (toDual ℝ H (u (φ n))) y)
      atTop (𝓝 (v y)) at h
    simpa only [StrongDual.toWeakDual_apply, toDual_apply_apply, hreal, hfx] using h

/-- If each test equation holds at every sufficiently fine Galerkin
level, a bounded sequence yields a solution of all test equations. -/
theorem exists_weak_solution_of_galerkin_tests
    {ι : Type*} (u : ℕ → H) {R : ℝ} (hR : ∀ n, ‖u n‖ ≤ R)
    (test : ι → H →L[ℝ] ℝ) (right : ι → ℝ)
    (hEquation : ∀ i, ∀ᶠ n in atTop, test i (u n) = right i) :
    ∃ x : H, ‖x‖ ≤ R ∧ ∀ i, test i x = right i := by
  obtain ⟨x, hx, φ, hφ, hlim⟩ := exists_subseq_weak_of_norm_le u hR
  refine ⟨x, hx, fun i => ?_⟩
  have heq : (fun n => test i (u (φ n))) =ᶠ[atTop] (fun _ => right i) :=
    hφ.tendsto_atTop.eventually (hEquation i)
  exact tendsto_nhds_unique (hlim (test i)) (tendsto_const_nhds.congr' heq.symm)

end WeakLimit

end DufetelleMath.Analysis
