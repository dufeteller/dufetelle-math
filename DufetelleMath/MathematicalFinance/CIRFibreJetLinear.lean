/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFibreBandInputs

/-! Linear operations and changes of derivative order for compatible fibre jets. -/

open Filter MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

namespace IsCIRFibreJet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {τ : Measure ℝ}
local notation "μ[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)
local notation "V[" i "]" => (Lp (Lp E 2 (μ[i])) 2 τ : Type _)
local notation "hw[" i "]" => continuous_cirScalarPriceWeight i
local notation "hp[" i "]" => cirScalarPriceWeight_pos i
local notation "G[" i "]" => weightedHilbertPriceSobolevGraph (H := E) hw[i] hp[i]
variable {n m : ℕ} {C C' : ℝ}

private theorem volume_ac (i : ℤ) : volume ≪ μ[i] :=
  withDensity_absolutelyContinuous' (hw[i]).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp[i] x)).ne')

private theorem graph {v : ∀ i : ℤ, ℕ → V[i]} (h : IsCIRFibreJet v n C) (i : ℤ) :
    ∀ᵐ t ∂τ, ∀ d < n, (v i d t,v i (d+1) t) ∈ G[i] :=
  (h.tests i).mono fun _ ht d hd =>
    mem_weightedHilbertPriceSobolevGraph_of_weakTests hw[i] hp[i] _ _ (ht d hd)

/-- Addition preserves the common fields and the weak derivative chain. -/
theorem add {v v' : ∀ i : ℤ, ℕ → V[i]} (h : IsCIRFibreJet v n C) (h' : IsCIRFibreJet v' n C') :
    IsCIRFibreJet (fun i d => v i d + v' i d) n (C + C') := by
  constructor
  · intro i d hd
    exact (norm_add_le _ _).trans (add_le_add (h.bound i d hd) (h'.bound i d hd))
  · intro i j d hd
    filter_upwards [h.centers i j d hd,h'.centers i j d hd,
      Lp.coeFn_add (v i d) (v' i d),Lp.coeFn_add (v j d) (v' j d)] with t ht ht' hi hj
    rw [hi,hj]
    filter_upwards [ht,ht',(volume_ac i).ae_eq (Lp.coeFn_add (v i d t) (v' i d t)),
      (volume_ac j).ae_eq (Lp.coeFn_add (v j d t) (v' j d t))] with x hx hx' h₁ h₂
    exact h₁.trans ((congrArg₂ (· + ·) hx hx').trans h₂.symm)
  · intro i
    filter_upwards [h.graph i,h'.graph i,
      ae_all_iff.mpr (fun d => Lp.coeFn_add (v i d) (v' i d))] with t ht ht' he
    intro d hd
    have hg : ((v i d + v' i d) t,(v i (d+1) + v' i (d+1)) t) ∈ G[i] := by
      rw [he d,he (d+1)]
      exact (G[i]).add_mem (ht d hd) (ht' d hd)
    exact weightedHilbertPriceSobolevGraph_weakTest hw[i] hp[i] ⟨_,hg⟩

/-- Scalar multiplication preserves all orders with the absolute-value bound. -/
theorem smul {v : ∀ i : ℤ, ℕ → V[i]} (h : IsCIRFibreJet v n C) (a : ℝ) :
    IsCIRFibreJet (fun i d => a • v i d) n (|a| * C) := by
  constructor
  · intro i d hd
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.bound i d hd) (abs_nonneg _)
  · intro i j d hd
    filter_upwards [h.centers i j d hd,Lp.coeFn_smul a (v i d),Lp.coeFn_smul a (v j d)] with t ht hi hj
    rw [hi,hj]
    filter_upwards [ht,(volume_ac i).ae_eq (Lp.coeFn_smul a (v i d t)),
      (volume_ac j).ae_eq (Lp.coeFn_smul a (v j d t))] with x hx h₁ h₂
    exact h₁.trans ((congrArg (a • ·) hx).trans h₂.symm)
  · intro i
    filter_upwards [h.graph i,ae_all_iff.mpr (fun d => Lp.coeFn_smul a (v i d))] with t ht he
    intro d hd
    have hg : ((a • v i d) t,(a • v i (d+1)) t) ∈ G[i] := by
      rw [he d,he (d+1)]
      exact (G[i]).smul_mem a (ht d hd)
    exact weightedHilbertPriceSobolevGraph_weakTest hw[i] hp[i] ⟨_,hg⟩

/-- Dropping the highest coordinates leaves the same uniform bound. -/
theorem truncate {v : ∀ i : ℤ, ℕ → V[i]} (h : IsCIRFibreJet v n C) (hm : m ≤ n) : IsCIRFibreJet v m C :=
  ⟨fun i d hd => h.bound i d (hd.trans hm),
   fun i j d hd => h.centers i j d (hd.trans hm),
   fun i => (h.tests i).mono fun _ ht d hd => ht d (hd.trans_le hm)⟩

/-- Reindexing by one yields the derivative jet with the original budget. -/
theorem derivative {v : ∀ i : ℤ, ℕ → V[i]} (h : IsCIRFibreJet v (n+1) C) :
    IsCIRFibreJet (fun i d => v i (d+1)) n C :=
  ⟨fun i d hd => h.bound i (d+1) (Nat.succ_le_succ hd),
   fun i j d hd => h.centers i j (d+1) (Nat.succ_le_succ hd),
   fun i => (h.tests i).mono fun _ ht d hd => ht (d+1) (Nat.succ_lt_succ hd)⟩

end IsCIRFibreJet

end DufetelleMath.MathematicalFinance
