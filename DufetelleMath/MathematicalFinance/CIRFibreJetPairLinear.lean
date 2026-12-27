/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFibreJetLinear
import DufetelleMath.MathematicalFinance.CIRFibreJetPair

/-! Linear operations on compatible light and heavy section jets. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {τ : Measure ℝ}
local notation "μ[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)
local notation "J[" H "]" => (∀ i : ℤ, ℕ → Lp (Lp H 2 (μ[i])) 2 τ)

namespace IsCIRFibreJetPair

variable {L : F →L[ℝ] E} {n m : ℕ} {B B' C C' : ℝ}

private theorem volume_ac (i : ℤ) : volume ≪ μ[i] :=
  withDensity_absolutelyContinuous' (continuous_cirScalarPriceWeight i).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (cirScalarPriceWeight_pos i x)).ne')

/-- Reindex by one at both weights and retain the same budget. -/
theorem derivative {v : J[E]} {v' : J[F]} (h : IsCIRFibreJetPair L v v' (n+1) B C) :
    IsCIRFibreJetPair L (fun i d => v i (d+1)) (fun i d => v' i (d+1)) n B C :=
  ⟨h.light.derivative,h.heavy.derivative,fun i =>
    (h.agree i).mono fun _ ht d hd => ht (d+1) (Nat.succ_le_succ hd)⟩

/-- Truncation does not disturb compatibility. -/
theorem truncate {v : J[E]} {v' : J[F]} (h : IsCIRFibreJetPair L v v' n B C) (hm : m ≤ n) :
    IsCIRFibreJetPair L v v' m B C :=
  ⟨h.light.truncate (Nat.succ_le_succ hm),h.heavy.truncate hm,fun i =>
    (h.agree i).mono fun _ ht d hd => ht d (hd.trans hm)⟩

/-- Scalar multiplication commutes with the common observation. -/
theorem smul {v : J[E]} {v' : J[F]} (h : IsCIRFibreJetPair L v v' n B C) (a : ℝ) :
    IsCIRFibreJetPair L (fun i d => a • v i d) (fun i d => a • v' i d) n (|a| * B) (|a| * C) := by
  refine ⟨h.light.smul a,h.heavy.smul a,?_⟩
  intro i
  filter_upwards [h.agree i,ae_all_iff.2 fun d => Lp.coeFn_smul a (v i d),
    ae_all_iff.2 fun d => Lp.coeFn_smul a (v' i d)] with t ht et et'
  intro d hd
  rw [et d,et' d]
  filter_upwards [ht d hd,(volume_ac i).ae_eq (Lp.coeFn_smul a (v i d t)),
    (volume_ac i).ae_eq (Lp.coeFn_smul a (v' i d t))] with x hx ex ex'
  exact (congrArg L ex').trans ((map_smul L a _).trans ((congrArg (a • ·) hx).trans ex.symm))

/-- The uniform budgets add componentwise. -/
theorem add {v w : J[E]} {v' w' : J[F]} (h : IsCIRFibreJetPair L v v' n B C)
    (g : IsCIRFibreJetPair L w w' n B' C') :
    IsCIRFibreJetPair L (fun i d => v i d + w i d) (fun i d => v' i d + w' i d)
      n (B+B') (C+C') := by
  refine ⟨h.light.add g.light,h.heavy.add g.heavy,?_⟩
  intro i
  filter_upwards [h.agree i,g.agree i,ae_all_iff.2 fun d => Lp.coeFn_add (v i d) (w i d),
    ae_all_iff.2 fun d => Lp.coeFn_add (v' i d) (w' i d)] with t ht gt et et'
  intro d hd
  rw [et d,et' d]
  filter_upwards [ht d hd,gt d hd,(volume_ac i).ae_eq (Lp.coeFn_add (v i d t) (w i d t)),
    (volume_ac i).ae_eq (Lp.coeFn_add (v' i d t) (w' i d t))] with x hx gx ex ex'
  exact (congrArg L ex').trans ((map_add L _ _).trans ((congrArg₂ (· + ·) hx gx).trans ex.symm))

end IsCIRFibreJetPair

end DufetelleMath.MathematicalFinance
