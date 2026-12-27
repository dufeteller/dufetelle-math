/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarketAlgebraMap
import DufetelleMath.MathematicalFinance.CIRObservedSourceBranch
import Foundations.Analysis.AnalyticSolutionBranch

/-! Pull back the physical fixed point to a normed market domain. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

variable {X Z Y Ω ι Θ κ : Type} {W : ι → Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (η : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (D : @PointwiseBanachAlgebraData Z Ω δ.1 δ.2)
    (p : ∀ j, Θ → κ → Z → W j) (a b : ∀ j, Θ → κ → X → W j) (K L : ℝ)
    (R : Z → Z → Y → Prop) (V : Z → Z → X → Y → Prop) (M N : ℝ)

    (U : Y → X → Prop) (H : ℝ) (stationary : Bool) (r d : ℝ)

    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : E → Ω → ℝ) (A ε : ℝ)

/-- The normalized source equation is solved for each admissible price surface,
using the negative variational pairing. The conclusion retains the moment,
flux and state observations and a Taylor estimate. -/
def HasObservedMarketBranch : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  letI := η.1
  letI := η.2
  ∃ (P Q : X →L[ℝ] Z) (S : (Z × Z) →L[ℝ] Y) (B : (Z × Z) →L[ℝ] X →L[ℝ] Y) (T : Y →L[ℝ] X)
      (J : E →L[ℝ] PointwiseBanachAlgebra D),
    ‖P‖ ≤ K ∧ ‖Q‖ ≤ L ∧ ‖S‖ ≤ M ∧ ‖B‖ ≤ N ∧ ‖T‖ ≤ H ∧
    (∀ x j t k, p j t k (P x) = a j t k x) ∧ (∀ x j t k, p j t k (Q x) = b j t k x) ∧
    (∀ z w, R z w (S (z,w))) ∧ (∀ z w x, V z w x (B (z,w) x)) ∧ (∀ y, U y (T y)) ∧
    ‖J‖ ≤ A ∧ (∀ w t, PointwiseBanachAlgebra.evalAlgHom t (J w) = m w t) ∧
    HasCIRSourceBranch D P Q S B (-T) (if stationary then S (D.one,D.one) else 0) r d ∧
    HasAnalyticSolutionBranch
      (fun w => IsCIRSourceFixedPoint D P Q S B (-T) (if stationary then S (D.one,D.one) else 0) (J w)) r ε

theorem hasObservedMarketBranch (he : 0 < ε) (hd : A*ε < d)
    (hu : HasObservedSourceBranch σ δ η D p a b K L R V M N U H stationary r d)
    (hm : @HasCIRMarketEmbedding Z Ω E δ.1 δ.2 _ _ D m A) :
    HasObservedMarketBranch σ δ η D p a b K L R V M N U H stationary r d m A ε := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  let _ := η.1
  let _ := η.2
  obtain ⟨P,Q,S,B,T,hP,hQ,hS,hB,hT,ep,eq,es,eb,et,_,_,h⟩ := hu
  obtain ⟨J,hJ,ej⟩ := hm
  exact ⟨P,Q,S,B,T,J,hP,hQ,hS,hB,hT,ep,eq,es,eb,et,hJ,ej,h,
    hasAnalyticSolutionBranch_comp (IsCIRSourceFixedPoint D P Q S B (-T)
      (if stationary then S (D.one,D.one) else 0)) J hJ he hd h⟩

/-- A single market radius for all shorter positive durations. -/
theorem exists_cirWeakMarketRadius {T₀ d : ℝ} (s : ℕ) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ T ≤ T₀, cirMarketAlgebraBudget T s*ε < d := by
  have hm : 0 ≤ max 1 (cirUniformScalarPriceProductBudget s) := zero_le_one.trans (le_max_left _ _)
  have hc : 0 ≤ cirMarketAlgebraBudget T₀ s := mul_nonneg hm (cirMarketJetBudget_nonneg T₀ s)
  let ε := d/(cirMarketAlgebraBudget T₀ s + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hh : (cirMarketAlgebraBudget T₀ s + 1)*ε = d := mul_div_cancel₀ _ (by positivity)
  refine ⟨ε,hε,fun T ht => ?_⟩
  have hmono : cirMarketAlgebraBudget T s ≤ cirMarketAlgebraBudget T₀ s :=
    mul_le_mul_of_nonneg_left (max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg _)) (by positivity))) hm
  exact (mul_le_mul_of_nonneg_right hmono hε.le).trans_lt (by linarith)

end DufetelleMath.MathematicalFinance
