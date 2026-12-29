/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UniformRealJets
import Foundations.Analysis.UniformAffineEvolutionDerivative
import Foundations.Analysis.SmoothInvertibleEvolution
import Foundations.Analysis.HigherTranslationDerivatives

/-! The fixed part of an evolution, including the time derivative, needs no uniform norm bound. -/

open Filter
open scoped ContDiff

set_option autoImplicit false
set_option Elab.async false
namespace DufetelleMath.Analysis

variable {ι : Type*} {X Y Z : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
  {n : ℕ} {d : ι → ℝ}

/-- Only the variation of the operator requires common derivative estimates.
Invertibility and the uniform inverse bound are required just at the origin. -/
theorem hasScaledRealJets_solution [∀ i, CompleteSpace (X i)]
    (P : ∀ i, ℝ → X i →L[ℝ] X i) (x : ∀ i, X i)
    (hP : ∀ i a b, P i (a+b) = (P i a).comp (P i b))
    (A : ∀ i, ℝ → X i →L[ℝ] Y i) (F : ∀ i, ℝ → Y i)
    (hA : HasUniformRealJets n (fun i t => A i t - A i 0))
    (hF : HasScaledRealJets n d F) (hd : ∀ i, 0 ≤ d i)
    (he : ∀ i t, A i t (P i t (x i)) = F i t)
    (hi : ∀ i, (A i 0).IsInvertible)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i u, ‖u‖ ≤ C * ‖A i 0 u‖) :
    HasScaledRealJets n d (fun i t => P i t (x i)) := by
  let u := fun i t => P i t (x i)
  have haa (i : ι) : ContDiff ℝ n (A i) := by
    have e : A i = fun t => (A i t - A i 0) + A i 0 :=
      funext fun _ => (sub_add_cancel _ _).symm
    exact e.symm ▸ ((hA.1 i).add (contDiff_const (c := A i 0)))
  have hu (i : ι) : ContDiff ℝ n (u i) :=
    contDiff_translationOrbit_of_contDiffAt (P i) (hP i) (x i)
      (contDiffAt_solution_of_eventually_linear_eq (A i) (F i) (u i)
        (haa i).contDiffAt (hF.1 i).contDiffAt (hi i) (Eventually.of_forall (he i)))
  obtain ⟨L,hL,h⟩ := hA.2
  obtain ⟨M,hM,g⟩ := hF.2
  have hh (i : ι) (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
      ‖iteratedDeriv k (A i) 0‖ ≤ L := by
    have ha := h i k hkn
    change ‖iteratedDeriv k (A i - fun _ => A i 0) 0‖ ≤ L*1 at ha
    have hc : ContDiff ℝ k (A i) := (haa i).of_le (by exact_mod_cast hkn)
    rw [iteratedDeriv_sub hc.contDiffAt contDiffAt_const,iteratedDeriv_const,
      ite_eq_right (Nat.ne_of_gt hk),sub_zero,mul_one] at ha
    exact ha
  obtain ⟨K,hK,b⟩ := exists_uniform_smoothLinearEvolution_derivative_bounds
    A F u n d (fun _ => L) (fun _ => M) hC (fun _ => hL) (fun _ => hM) hd
    haa hF.1 hu he hb hh g
  exact ⟨hu,K,hK,fun i k hk => b k hk i⟩

end DufetelleMath.Analysis
