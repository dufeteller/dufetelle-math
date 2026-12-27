/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.GaussianFixingsBackgroundDensity

/-! Identification of fixing vectors from their terminal equations. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A path satisfying the prescribed terminal recursion is the path
obtained by applying the terminal transports in sequence. -/
theorem gaussianTerminalFixings_eq_of_recursion
    (F : (k : ℕ) → (Fin k → ℝ) → ℝ ≃o ℝ) (n : ℕ)
    (g x : Fin n → ℝ)
    (h : ∀ i : Fin n, x i = F i.val (fun j => x ⟨j.val,j.isLt.trans i.isLt⟩) (g i)) :
    x = gaussianTerminalFixings F n g := by
  induction n with
  | zero =>
    exact Subsingleton.elim _ _
  | succ k ih =>
    let seen := fun y : Fin (k+1) → ℝ => fun i : Fin k => y i.castSucc
    have hPrefix : seen x = gaussianTerminalFixings F k (seen g) :=
      ih (seen g) (seen x) (fun i => h i.castSucc)
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [gaussianTerminalFixings,Fin.snoc_last,← hPrefix]
      exact h (Fin.last k)
    · rw [gaussianTerminalFixings,Fin.snoc_castSucc,← hPrefix]

/-- A fixing vector identified by its own terminal equations has the
conditional product density of the same transition family. -/
theorem map_recursively_identified_gaussian_fixings
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : Ω → E) (G X : Ω → Fin n → ℝ)
    (hξ : Measurable ξ) (hG : Measurable G) (hInd : IndepFun ξ G μ)
    (hLaw : μ.map G = Measure.pi (fun _ => gaussianReal 0 1))
    (F : E → (k : ℕ) → (Fin k → ℝ) → ℝ ≃o ℝ)
    (J : E → (k : ℕ) → (Fin k → ℝ) → ℝ → ℝ)
    (hF : ∀ e k x z, HasDerivAt (F e k x) (J e k x z) z)
    (hJ : ∀ e k x z, 0 < J e k x z)
    (hm : ∀ k, Measurable (fun z : E × ((Fin k → ℝ) × ℝ) => F z.1 k z.2.1 z.2.2))
    (p : E → (k : ℕ) → ((Fin k → ℝ) × ℝ) → ℝ≥0∞)
    (hp : ∀ e k x y, p e k (x,y) = ENNReal.ofReal
      (gaussianTransportDensity ((F e k x).symm y) (J e k x ((F e k x).symm y))))
    (hpm : ∀ k, Measurable (fun z : E × ((Fin k → ℝ) × ℝ) => p z.1 k z.2))
    (hRec : ∀ᵐ ω ∂μ, ∀ i : Fin n,
      X ω i = F (ξ ω) i.val (fun j => X ω ⟨j.val,j.isLt.trans i.isLt⟩) (G ω i)) :
    μ.map (fun ω => (ξ ω,X ω)) =
      ((μ.map ξ).prod volume).withDensity
        (fun x : E × (Fin n → ℝ) => gaussianTerminalFixingsDensity (p x.1) n x.2) := by
  have hEq : (fun ω => (ξ ω,X ω)) =ᵐ[μ] fun ω => (ξ ω,gaussianTerminalFixings (F (ξ ω)) n (G ω)) :=
    hRec.mono (fun ω hω => congrArg (Prod.mk (ξ ω))
      (gaussianTerminalFixings_eq_of_recursion (F (ξ ω)) n (G ω) (X ω) hω))
  exact (Measure.map_congr hEq).trans
    (map_gaussian_fixings_with_background μ n ξ G hξ hG hInd hLaw F J hF hJ hm p hp hpm)

/-- Each coordinate of the recursively transported fixing vector is
obtained by its own terminal map at the observed previous fixings. -/
theorem gaussianTerminalFixings_apply_eq
    (F : (k : ℕ) → (Fin k → ℝ) → ℝ ≃o ℝ) (n : ℕ) (g : Fin n → ℝ) (i : Fin n) :
    let x := gaussianTerminalFixings F n g
    x i = F i.val (fun j => x ⟨j.val,j.isLt.trans i.isLt⟩) (g i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    let gn := fun j : Fin n => g j.castSucc
    let seen := gaussianTerminalFixings F n gn
    let terminal := F n seen (g (Fin.last n))
    have hCast (j : Fin n) : Fin.snoc (α := fun _ : Fin (n+1) => ℝ) seen terminal j.castSucc = seen j :=
      Fin.snoc_castSucc (α := fun _ : Fin (n+1) => ℝ) terminal seen j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change Fin.snoc (α := fun _ : Fin (n+1) => ℝ) seen terminal (Fin.last n) = F n (fun j : Fin n => Fin.snoc (α := fun _ : Fin (n+1) => ℝ) seen terminal j.castSucc)
        (g (Fin.last n))
      rw [Fin.snoc_last]
      simp only [hCast,terminal]
    · change Fin.snoc (α := fun _ : Fin (n+1) => ℝ) seen terminal k.castSucc =
        F k.val (fun j : Fin k.val => Fin.snoc (α := fun _ : Fin (n+1) => ℝ) seen terminal (⟨j.val,j.isLt.trans k.isLt⟩ : Fin n).castSucc)
          (g k.castSucc)
      simp only [hCast]
      exact ih gn k

/-- Under the transported fixing law the recovered Gaussian coordinate
is exactly the original reserve on each cell. -/
theorem gaussianTerminalFixings_recover_reserve
    (F : (k : ℕ) → (Fin k → ℝ) → ℝ ≃o ℝ) (n : ℕ) (g : Fin n → ℝ) (i : Fin n) :
    let x := gaussianTerminalFixings F n g
    (F i.val (fun j => x ⟨j.val,j.isLt.trans i.isLt⟩)).symm (x i) = g i := by
  intro x
  have he := gaussianTerminalFixings_apply_eq F n g i
  change x i = F i.val (fun j => x ⟨j.val,j.isLt.trans i.isLt⟩) (g i) at he
  rw [he,OrderIso.symm_apply_apply]

end DufetelleMath.MathematicalFinance
