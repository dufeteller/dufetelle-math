/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceJet
import Foundations.Analysis.ClosedSubmoduleBochnerLift

/-! Assemble a mixed scalar price jet from strong and Bochner coordinates. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
variable {T : ℝ} (hT : 0 ≤ T)
local notation "H" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ w)) : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V[" n "]" => (lp (fun _ : Fin (n+1) => H) ⊤ : Type)
local notation "J[" n "]" => weightedScalarPriceJet hw hp n

private noncomputable def entry (n : ℕ) (k : Fin (n+1)) : H →L[ℝ] V[n] :=
  lp.singleContinuousLinearMap ℝ (fun _ : Fin (n+1) => H) ⊤ k

private theorem entry_sum_apply (n : ℕ) (f : Fin (n+1) → H) (k : Fin (n+1)) :
    (∑ i, entry (w := w) n i (f i)) k = f k := by
  simp only [entry,lp.singleContinuousLinearMap_apply,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_single,
    Finset.sum_pi_single,Finset.mem_univ,ite_true]

private theorem norm_entry_le (n : ℕ) (k : Fin (n+1)) : ‖entry (w := w) n k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [entry,lp.singleContinuousLinearMap_apply, lp.norm_single (by simp : (0 : ℝ≥0∞) < ⊤),one_mul]

private theorem assemble_weightedScalarPriceStrongJet (n : ℕ)
    (c : Fin (n+1) → C(Θ,H)) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ k, ‖c k‖ ≤ B)
    (hStrong : ∀ (t : Θ) (k : Fin n) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, c k.succ t x*φ x) = -(∫ x, c k.castSucc t x*deriv φ x)) :
    ∃ U : C(Θ,J[n]), ‖U‖ ≤ B ∧ ∀ t k, (U t).val k = c k t := by
  let u (t : Θ) : V[n] := ∑ k, entry n k (c k t)
  have hu (t : Θ) (k : Fin (n+1)) : u t k = c k t := entry_sum_apply n _ k
  have huCont : Continuous u := continuous_finsetSum _ fun k _ => (entry n k).continuous.comp (c k).continuous
  have huMem (t : Θ) : u t ∈ J[n] := (mem_weightedScalarPriceJet_iff hw hp n _).mpr fun k φ hφ hφC => by
    rw [hu t k.succ,hu t k.castSucc]
    exact hStrong t k φ hφ hφC
  let u' : C(Θ,J[n]) := ⟨fun t => ⟨u t,huMem t⟩,huCont.subtype_mk _⟩
  have huBound : ‖u'‖ ≤ B := (ContinuousMap.norm_le _ hB).mpr fun t => by
    change ‖u t‖ ≤ B
    apply lp.norm_le_of_forall_le hB
    intro k
    rw [hu t k]
    exact (ContinuousMap.norm_coe_le_norm (c k) t).trans (hc k)
  exact ⟨u',huBound,hu⟩

private theorem assemble_weightedScalarPriceBochnerJet (n : ℕ)
    (f : Fin (n+1) → Lp H 2 τ) {C : ℝ} (hf : ∀ k, ‖f k‖ ≤ C)
    (hWeak : ∀ᵐ t ∂τ, ∀ (k : Fin n) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f k.succ t x*φ x) = -(∫ x, f k.castSucc t x*deriv φ x)) :
    ∃ U : Lp (J[n] : Type) 2 τ, ‖U‖ ≤ (n+1 : ℝ)*C ∧ ∀ᵐ t ∂τ, ∀ k, (U t).val k = f k t := by
  let F (k : Fin (n+1)) := (entry (w := w) (n) k).compLpL 2 τ
  let v : Lp V[n] 2 τ := ∑ k, F k (f k)
  have hvEval : ∀ᵐ t ∂τ, ∀ k, v t k = f k t := by
    have hTerms : ∀ᵐ t ∂τ, ∀ k, F k (f k) t = entry (n) k (f k t) :=
      ae_all_iff.2 fun k => (entry (n) k).coeFn_compLpL (f k)
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k => F k (f k)),hTerms] with t ht ht'
    have he : v t = ∑ k, entry (n) k (f k t) :=
      ht.trans (Finset.sum_congr rfl fun k _ => ht' k)
    exact fun k => (congrArg (fun z : V[n] => z k) he).trans (entry_sum_apply (n) _ k)
  have hvMem : ∀ᵐ t ∂τ, v t ∈ J[n] := by
    filter_upwards [hvEval,hWeak] with t ht ht'
    refine (mem_weightedScalarPriceJet_iff hw hp (n) _).mpr fun k φ hφ hφC => ?_
    rw [ht k.succ,ht k.castSucc]
    exact ht' k φ hφ hφC
  obtain ⟨v',hvNorm,hvRep⟩ := exists_closedSubmoduleBochnerLift J[n] v hvMem
  have hvBound : ‖v'‖ ≤ (n+1 : ℝ)*C := by
    rw [hvNorm]
    calc
      ‖v‖ ≤ ∑ k, ‖F k (f k)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin (n+1), C := Finset.sum_le_sum fun k _ =>
        ((F k).le_opNorm _).trans ((mul_le_mul ((entry (n) k).norm_compLpL_le.trans (norm_entry_le (n) k))
          (hf k) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      _ = (n+1 : ℝ)*C := by simp [Nat.cast_add]
  have hv' : ∀ᵐ t ∂τ, ∀ k, (v' t).val k = f k t := by
    filter_upwards [hvRep,hvEval] with t ht ht'
    exact fun k => (congrArg (fun z : V[n] => z k) ht).trans (ht' k)
  exact ⟨v',hvBound,hv'⟩

/-- The measured higher jet and its strong lower trace assemble with a
uniform time budget whenever the coordinates have the same representatives. -/
theorem exists_weightedScalarPriceTimeJet_of_coordinates (s : ℕ)
    (c : Fin (s+1) → C(Θ,H)) (f : Fin (s+2) → Lp H 2 τ)
    {B C : ℝ} (hB : 0 ≤ B) (hc : ∀ k, ‖c k‖ ≤ B) (hf : ∀ k, ‖f k‖ ≤ C)
    (hTrace : ∀ k, (fun t => c k (clampTimeInterval hT t)) =ᵐ[τ] f k.castSucc)
    (hStrong : ∀ (t : Θ) (k : Fin s) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, c k.succ t x*φ x) = -(∫ x, c k.castSucc t x*deriv φ x))
    (hWeak : ∀ᵐ t ∂τ, ∀ (k : Fin (s+1)) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f k.succ t x*φ x) = -(∫ x, f k.castSucc t x*deriv φ x)) :
    ∃ U : weightedScalarPriceTimeJet hw hp hT s, ‖U‖ ≤ max B ((s+2 : ℝ)*C) ∧
      (∀ t k, (U.val.1 t).val k = c k t) ∧ (∀ᵐ t ∂τ, ∀ k, (U.val.2 t).val k = f k t) := by
  have su := @assemble_weightedScalarPriceStrongJet w hw hp T s c B hB hc hStrong
  let u' : C(Θ,J[s]) := su.choose
  have huBound : ‖u'‖ ≤ B := su.choose_spec.1
  have hu (t : Θ) (k : Fin (s+1)) : (u' t).val k = c k t := su.choose_spec.2 t k
  have sv := @assemble_weightedScalarPriceBochnerJet w hw hp T (s+1) f C hf hWeak
  let v' : Lp (J[s+1] : Type) 2 τ := sv.choose
  have hvBound : ‖v'‖ ≤ (((s+1 : ℕ) : ℝ)+1)*C := sv.choose_spec.1
  have hv' : ∀ᵐ t ∂τ, ∀ k, (v' t).val k = f k t := sv.choose_spec.2
  have hVB : ‖v'‖ ≤ (s+2 : ℝ)*C := hvBound.trans_eq (by rw [Nat.cast_add,Nat.cast_one]; ring)
  let R := weightedScalarPriceJet_restrict hw hp (Nat.le_succ s)
  have hCompat : (u',v') ∈ weightedScalarPriceTimeJet hw hp hT s := by
    apply (mem_timeContinuousImageGraph_iff hT R _ _).mpr
    filter_upwards [ae_all_iff.2 hTrace,hv'] with t ht ht'
    have hValues (k : Fin (s+1)) : (u' (clampTimeInterval hT t)).val k = (R (v' t)).val k :=
      (hu _ k).trans ((ht k).trans (ht' k.castSucc).symm)
    exact Subtype.ext (lp.ext (funext hValues))
  exact ⟨⟨(u',v'),hCompat⟩,max_le_max huBound hVB,hu,hv'⟩

end DufetelleMath.Analysis
