/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Optimization.RationalCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.LinearCombination

/-! Rational approximation preserving exact affine equalities. -/

open Filter
open scoped BigOperators Topology

namespace DufetelleMath.Optimization

private theorem approximation_fin {I : Type*} (n : ℕ) (A : I → Fin n → ℚ) (b : I → ℚ)
    (x : Fin n → ℝ) (hx : ∀ i, ∑ j, (A i j : ℝ) * x j = (b i : ℝ)) :
    ∃ z : ℕ → Fin n → ℚ,
      (∀ k i, ∑ j, A i j * z k j = b i) ∧ Tendsto (fun k j => (z k j : ℝ)) atTop (𝓝 x) := by
  induction n generalizing b with
  | zero =>
    refine ⟨fun _ j => j.elim0, fun k i => ?_, tendsto_pi_nhds.mpr fun j => j.elim0⟩
    have hb : (0 : ℝ) = (b i : ℝ) := by simpa using hx i
    simpa using (show (0 : ℚ) = b i by exact_mod_cast hb)
  | succ n ih =>
    classical
    let tailA : I → Fin n → ℚ := fun i j => A i j.succ
    let y : Fin n → ℝ := fun j => x j.succ
    have hx' (i : I) : (A i 0 : ℝ) * x 0 + (∑ j, (tailA i j : ℝ) * y j) = (b i : ℝ) := by
      simpa only [Fin.sum_univ_succ] using hx i
    by_cases hz : ∀ i, A i 0 = 0
    · have htail (i : I) : ∑ j, (tailA i j : ℝ) * y j = (b i : ℝ) := by
        simpa [hz i] using hx' i
      obtain ⟨z, hq, ht⟩ := ih tailA b y htail
      obtain ⟨v, _, _, hv⟩ := Real.exists_seq_rat_strictMono_tendsto (x 0)
      refine ⟨fun k => Fin.cases (v k) (z k), ?_, tendsto_pi_nhds.mpr ?_⟩
      · intro k i
        simpa [Fin.sum_univ_succ, hz i, tailA] using hq k i
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [Fin.cases_zero] using hv
        · simpa only [Fin.cases_succ] using tendsto_pi_nhds.mp ht j
    · obtain ⟨p, hp⟩ := not_forall.mp hz
      have hpR : (A p 0 : ℝ) ≠ 0 := by exact_mod_cast hp
      let factor (i : I) := A i 0 / A p 0
      have hfactor (i : I) : factor i * A p 0 = A i 0 := div_mul_cancel₀ _ hp
      have hfactorR (i : I) : (factor i : ℝ) * (A p 0 : ℝ) = (A i 0 : ℝ) := by
        exact_mod_cast hfactor i
      let reducedA : I → Fin n → ℚ := fun i j => tailA i j - factor i * tailA p j
      let reducedB : I → ℚ := fun i => b i - factor i * b p
      have hreduced (i : I) : ∑ j, (reducedA i j : ℝ) * y j = (reducedB i : ℝ) := by
        have hrel := congrArg (fun w : ℝ => w * x 0) (hfactorR i)
        change (∑ j, ((tailA i j - factor i * tailA p j : ℚ) : ℝ) * y j) =
          ((b i - factor i * b p : ℚ) : ℝ)
        push_cast
        simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
        linear_combination hx' i - (factor i : ℝ) * hx' p + hrel
      obtain ⟨z, hq, ht⟩ := ih reducedA reducedB y hreduced
      let head (v : Fin n → ℚ) := (b p - ∑ j, tailA p j * v j) / A p 0
      have hhead (k : ℕ) : A p 0 * head (z k) + (∑ j, tailA p j * z k j) = b p := by
        change A p 0 * ((b p - ∑ j, tailA p j * z k j) / A p 0) +
          (∑ j, tailA p j * z k j) = b p
        rw [mul_comm (A p 0), div_mul_cancel₀ _ hp]
        ring
      have hx0 : x 0 = ((b p : ℝ) - ∑ j, (tailA p j : ℝ) * y j) / (A p 0 : ℝ) := by
        apply (eq_div_iff hpR).mpr
        linarith [hx' p]
      refine ⟨fun k => Fin.cases (head (z k)) (z k), ?_, tendsto_pi_nhds.mpr ?_⟩
      · intro k i
        rw [Fin.sum_univ_succ]
        change A i 0 * head (z k) + ∑ j, tailA i j * z k j = b i
        have hr := hq k i
        change ∑ j, (tailA i j - factor i * tailA p j) * z k j = b i - factor i * b p at hr
        simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at hr
        have hrel := congrArg (fun w : ℚ => w * head (z k)) (hfactor i)
        linear_combination hr + factor i * hhead k - hrel
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cases_zero]
          have hsum : Tendsto (fun k => ∑ j, (tailA p j : ℝ) * (z k j : ℝ)) atTop
              (𝓝 (∑ j, (tailA p j : ℝ) * y j)) :=
            tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.mul (tendsto_pi_nhds.mp ht j))
          rw [hx0]
          simpa [head] using (tendsto_const_nhds.sub hsum).div_const (A p 0 : ℝ)
        · simpa only [Fin.cases_succ] using tendsto_pi_nhds.mp ht j

/-- Rational vectors solving a rational linear system are dense in its set of real solutions. -/
theorem exists_rat_seq_of_affine_equalities {I J : Type*} [Fintype J]
    (A : I → J → ℚ) (b : I → ℚ) (x : J → ℝ)
    (hx : ∀ i, ∑ j, (A i j : ℝ) * x j = (b i : ℝ)) :
    ∃ z : ℕ → J → ℚ,
      (∀ k i, ∑ j, A i j * z k j = b i) ∧ Tendsto (fun k j => (z k j : ℝ)) atTop (𝓝 x) := by
  classical
  let e := Fintype.equivFin J
  have he (i : I) : ∑ j, (A i (e.symm j) : ℝ) * x (e.symm j) = (b i : ℝ) :=
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans (hx i)
  obtain ⟨z, hz, ht⟩ := approximation_fin _ (fun i j => A i (e.symm j)) b (fun j => x (e.symm j)) he
  refine ⟨fun k j => z k (e j), fun k i => ?_, tendsto_pi_nhds.mpr fun j => ?_⟩
  · rw [← hz k i]
    exact Fintype.sum_equiv e _ _ fun j => by simp
  · simpa only [e.symm_apply_apply] using tendsto_pi_nhds.mp ht (e j)

end DufetelleMath.Optimization
