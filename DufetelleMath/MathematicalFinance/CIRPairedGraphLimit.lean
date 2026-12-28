/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.StrongTransposeLimit
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import DufetelleMath.MathematicalFinance.CIRPhysicalJetEquation

/-! Stability of the triangular pair of graph equations under strong approximation. -/

open Filter
open scoped Topology
set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {F₀ F₁ G₀ G₁ Y₀ Y₁ : Type}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]

local notation "Eqn" => PairedGraphEquation F₀ F₁ G₀ G₁ Y₀ Y₁

/-- Operator and source convergence for a system with a triangular rank contribution. -/
structure PairedGraphLimit (A : ℕ → Eqn) (P : Eqn) : Prop where
  light : HasStrongTransposeLimit (fun i => (A i).light) P.light
  heavy : HasStrongTransposeLimit (fun i => (A i).heavy) P.heavy
  raw : ∀ f, Tendsto (fun i => (A i).raw f) atTop (𝓝 (P.raw f))
  ranked : ∀ g (u : ℕ → G₀) x, Tendsto u atTop (𝓝 x) →
    Tendsto (fun i => (A i).ranked g (u i)) atTop (𝓝 (P.ranked g x))

variable {A : ℕ → PairedGraphEquation F₀ F₁ G₀ G₁ Y₀ Y₁}
    {P : PairedGraphEquation F₀ F₁ G₀ G₁ Y₀ Y₁}
    {B₀ B₁ : ℝ} {r : F₁ → F₀} {m : G₀ → G₁ → Prop}
    (h : PairedGraphLimit A P) (R : ∀ i, PairedGraphResolution (A i) B₀ B₁ r m)

include h R

/-- A solution of the limiting triangular system determines the strong limit. -/
theorem PairedGraphLimit.tendsto_of_equations (g : F₁) (x : G₀ × G₁)
    (hx : P.light x.1 = P.raw (r g)) (hy : P.heavy x.2 = P.ranked g x.1) :
    Tendsto (fun i => (R i).solve g) atTop (𝓝 x) := by
  have l : Tendsto (fun i => ((R i).solve g).1) atTop (𝓝 x.1) := by
    refine tendsto_solutions_of_strongLimit _ _ (fun i => (R i).boundLight) h.light.1 _ _ ?_
    rw [hx]
    exact (h.raw (r g)).congr' (Eventually.of_forall fun i => ((R i).light _ _ rfl).symm)
  have w : Tendsto (fun i => ((R i).solve g).2) atTop (𝓝 x.2) := by
    refine tendsto_solutions_of_strongLimit _ _ (fun i => (R i).boundHeavy) h.heavy.1 _ _ ?_
    rw [hy]
    exact (h.ranked _ _ _ l).congr' (Eventually.of_forall fun i => ((R i).heavy g).symm)
  exact l.prodMk_nhds w

/-- The diagonal bounds need not be the same in the approximation and in the limit. -/
theorem PairedGraphLimit.tendsto_solve {C₀ C₁ : ℝ} (S : PairedGraphResolution P C₀ C₁ r m)
    (g : F₁) : Tendsto (fun i => (R i).solve g) atTop (𝓝 (S.solve g)) :=
  h.tendsto_of_equations R g _ (S.light _ _ rfl) (S.heavy g)

omit h R in
private theorem onto_of_inverse {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : E →L[ℝ] Y} (hd : D.IsInvertible) :
    Function.Surjective D := by
  obtain ⟨e,he⟩ := hd
  subst D
  exact e.surjective

/-- The limiting diagonal operators remain invertible with the same estimates.
The rank term is evaluated at the full limiting light solution. -/
theorem PairedGraphLimit.nonempty_resolution [CompleteSpace G₀] [CompleteSpace G₁]
    [CompleteSpace Y₀] [CompleteSpace Y₁] (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    [CompleteSpace F₁]
    (hm : ∀ (u : ℕ → G₀ × G₁) x, Tendsto u atTop (𝓝 x) → (∀ i, m (u i).1 (u i).2) → m x.1 x.2) :
    Nonempty (PairedGraphResolution P B₀ B₁ r m) := by
  have h₀ := isInvertible_of_strongLimit_and_transpose _ _ hB₀
    (fun i => onto_of_inverse (R i).invLight) (fun i => (R i).boundLight) h.light.1 h.light.2
  have h₁ := isInvertible_of_strongLimit_and_transpose _ _ hB₁
    (fun i => onto_of_inverse (R i).invHeavy) (fun i => (R i).boundHeavy) h.heavy.1 h.heavy.2
  obtain ⟨e₀,he₀⟩ := h₀.1
  obtain ⟨e₁,he₁⟩ := h₁.1
  let v (g : F₁) := e₀.symm (P.raw (r g))
  let w (g : F₁) := e₁.symm (P.ranked g (v g))
  have ev (g : F₁) : P.light (v g) = P.raw (r g) := by
    rw [← he₀]
    exact e₀.apply_symm_apply _
  have ew (g : F₁) : P.heavy (w g) = P.ranked g (v g) := by
    rw [← he₁]
    exact e₁.apply_symm_apply _
  have lim (g : F₁) := h.tendsto_of_equations R g (v g,w g) (ev g) (ew g)
  obtain ⟨U,hu⟩ := banach_steinhaus (g := fun i => (R i).solve) (fun g => by
    obtain ⟨C,hC⟩ := (lim g).norm.bddAbove_range
    exact ⟨C, fun i => hC (Set.mem_range_self i)⟩)
  have hU := (norm_nonneg _).trans (hu 0)
  obtain ⟨S,_,hs⟩ := exists_strongLimit_of_cauchySeq (fun i => (R i).solve) hU hu
    (fun g => (lim g).cauchySeq)
  have eq (g : F₁) : S g = (v g,w g) := tendsto_nhds_unique (hs g) (lim g)
  refine ⟨⟨S,h₀.1,h₁.1,h₀.2,h₁.2,?_,?_,?_⟩⟩
  · intro f g ef
    rw [eq,← ef]
    exact ev g
  · intro g
    rw [eq]
    exact ew g
  · exact fun g => hm _ _ (hs g) (fun i => (R i).agree g)

end DufetelleMath.MathematicalFinance
