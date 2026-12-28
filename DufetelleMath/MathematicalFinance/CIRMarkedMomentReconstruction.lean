/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedTotalPivot
import DufetelleMath.MathematicalFinance.CIRUniformMarkedFactorJet
import Foundations.Analysis.ObservedAffineBilinear
import Mathlib.Analysis.Analytic.Linear

/-! Reconstruction of the joint perturbation from its marked total gamma traces. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- Uniform operator bound for the bilinear part of the denominator. -/
noncomputable def cirMarkedMomentBudget (ν : ℝ) (s : ℕ) :=
  cirMarkedFactorJetBound ν s 1 1

private theorem factor_bound (ν : ℝ) (s : ℕ) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) :
    cirMarkedFactorJetBound ν s C B = cirMarkedMomentBudget ν s*C*B := by
  unfold cirMarkedMomentBudget cirMarkedFactorJetBound
  dsimp only
  rw [max_mul_of_nonneg _ _ hC,max_mul_of_nonneg _ _ hB]
  simp only [mul_one,mul_assoc]

private theorem affine_precomp {A B C : Type}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    {f : B → C} {g : A → B} (hf : IsLinearMap ℝ (fun v => f v - f 0))
    (hg : IsLinearMap ℝ g) : IsLinearMap ℝ (fun u => f (g u) - f (g 0)) := by
  rw [hg.map_zero]
  exact ((hf.mk' _).comp (hg.mk' _)).isLinear

variable {ν rate T : ℝ} {X Z Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "γ" => gammaMeasure ν rate
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "H[" j "]" => (Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) false) : Type)
local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)

/-- Linearity in an explicitly specified normed structure. -/
def IsCIRLinearObservation {A B : Type} [AddCommGroup B] [Module ℝ B]
    (σ : Σ G : NormedAddCommGroup A, @NormedSpace ℝ A _ G.toSeminormedAddCommGroup)
    (f : A → B) : Prop :=
  letI := σ.1
  letI := σ.2
  IsLinearMap ℝ f

/-- The marked total moment is jointly analytic, with a linear reference term
and a continuous bilinear interaction. Its traces are ordinary price a.e. -/
def HasCIRMarkedMoment (ν rate T : ℝ)
    (σ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (p : ∀ j : ℤ, Icc (0 : ℝ) T → Y → W[j])
    (a : ∀ j : ℤ, Icc (0 : ℝ) T → Z → Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) false))
    (e : X → Icc (0 : ℝ) T → State → ℝ) (K R : ℝ) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ (L : X →L[ℝ] Y) (F : X →L[ℝ] Z →L[ℝ] Y), ‖L‖ ≤ K*R ∧ ‖F‖ ≤ K ∧
    (∀ v, AnalyticAt ℝ (fun w : X × Z => L w.1 + F w.1 w.2) v) ∧
    ∀ x u j t, ∀ᵐ r : ℝ ∂volume, p j t (L x + F x u) r =
      ∫ y, (rate*y/ν)*e x t (r,y)*(1 + a j t u (r,y)) ∂gammaMeasure ν rate

/-- Recover both operators with the original numerical constants from existence
and an a priori bound. No operator norm continuity of the time slices is needed. -/
theorem hasCIRMarkedMoment_of_traces (hν : 1 < ν) (hr : 0 < rate)
    (σ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (p : ∀ j : ℤ, Θ → Y → W[j])
    (hl : ∀ j t, IsCIRLinearObservation δ (p j t))
    (hp : ∀ y z, (∀ j t, p j t y = p j t z) → y = z)
    (a : ∀ j : ℤ, Θ → Z → H[j])
    (ha : ∀ j t, IsCIRLinearObservation σ (a j t))
    (e : X → Θ → State → ℝ) (hm : ∀ x t, Measurable (e x t))
    (hb : ∀ x t, ∃ C : ℝ, ∀ z, ‖e x t z‖ ≤ C)
    (he : ∀ t z, IsLinearMap ℝ (fun x => e x t z)) (s : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (h : letI := σ.1; letI := δ.1; ∀ x u, ∃ U,
      ‖U‖ ≤ cirMarkedFactorJetBound ν s ‖x‖ (R+‖u‖) ∧
      ∀ j t, ∀ᵐ r : ℝ ∂volume, p j t U r =
        ∫ y, (rate*y/ν)*e x t (r,y)*(1 + a j t u (r,y)) ∂γ) :
    HasCIRMarkedMoment ν rate T σ δ p a e (cirMarkedMomentBudget ν s) R := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  have q (j : ℤ) (t : Θ) := exists_cirMarkedTotalPivot hν hr j false
    (fun x => e x t) (fun x => hm x t) (fun x => hb x t) (he t)
  let A (i : ℤ × Θ) (x : X) (u : Z) := (q i.1 i.2).choose x (a i.1 i.2 u)
  have hK : 0 ≤ cirMarkedMomentBudget ν s := by
    unfold cirMarkedMomentBudget cirMarkedFactorJetBound
    dsimp only
    exact le_max_of_le_left (by positivity)
  have lift := exists_continuousAffineBilinear_of_observations
    (ι := ℤ × Θ) (W := fun i => W[i.1]) (fun i => p i.1 i.2) (fun i => hl i.1 i.2)
    (fun y z h' => hp y z fun j t => h' (j,t)) A
    (fun i u => (q i.1 i.2).choose_spec.1 (a i.1 i.2 u))
    (fun i x => affine_precomp (f := (q i.1 i.2).choose x) (g := a i.1 i.2) ((q i.1 i.2).choose_spec.2.1 x) (ha i.1 i.2)) hK hR
  have result := lift (by
    intro x u
    refine (h x u).elim fun U hU => ⟨U,?_,?_⟩
    · exact hU.1.trans_eq (factor_bound ν s (norm_nonneg x) (add_nonneg hR (norm_nonneg u)))
    · rintro ⟨j,t⟩
      apply Lp.ext
      exact (withDensity_absolutelyContinuous _ _).ae_le
        (Filter.EventuallyEq.trans (hU.2 j t) ((q j t).choose_spec.2.2 x (a j t u)).symm))
  refine result.elim fun L hL => hL.elim fun F hF =>
    ⟨L,F,hF.1,hF.2.1,fun v => ?_,fun x u j t => ?_⟩
  · exact ((L.analyticAt _).comp analyticAt_fst).add (F.analyticAt_bilinear v)
  · have eq : p j t (L x + F x u) = (q j t).choose x (a j t u) := hF.2.2 x u (j,t)
    rw [eq]
    exact (q j t).choose_spec.2.2 x (a j t u)

end DufetelleMath.MathematicalFinance
