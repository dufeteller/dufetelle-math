/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SmoothBoundaryTimeJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Gluing smooth functions on adjacent time cylinders. Agreement of
the normal time jets along each entire price line suffices. -/

open Set Filter
open scoped ContDiff

noncomputable section

namespace LSV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem timeJetWithin_fderivWithin {S : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ S)
    (hi : S ⊆ closure (interior S)) {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ ∞ f S) (n : ℕ) :
    EqOn (timeJetWithin S (fderivWithin ℝ f S) n)
      (fderivWithin ℝ (timeJetWithin S f n) S) S := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
      intro w hw
      let g := timeJetWithin S f n
      have hg := timeJetWithin_contDiffOn hu hf n
      have hd := ((hg.fderivWithin (m := ∞) hu (by simp)).differentiableOn (by simp)) w hw
      have sym := (hg w hw).isSymmSndFDerivWithinAt (by simp) hu (hi hw) hw
      change fderivWithin ℝ (timeJetWithin S (fderivWithin ℝ f S) n) S w (1,0) =
        fderivWithin ℝ (fun z => fderivWithin ℝ g S z (1,0)) S w
      rw [fderivWithin_congr' ih hw, fderivWithin_clm_apply (hu w hw) hd (differentiableWithinAt_const ((1,0) : ℝ × ℝ))]
      apply ContinuousLinearMap.ext
      intro v
      simpa only [fderivWithin_const_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply] using sym.eq (1,0) v

private theorem fderivWithin_eq_of_timeJetWithin_eq {A B : Set ℝ}
    {f g : ℝ × ℝ → E} (hf : ContDiffOn ℝ ∞ f (A ×ˢ univ))
    (hg : ContDiffOn ℝ ∞ g (B ×ˢ univ)) {t : ℝ} (htA : t ∈ A) (htB : t ∈ B)
    (hv : ∀ x, f (t,x) = g (t,x))
    (hd : ∀ x, timeJetWithin (A ×ˢ univ) f 1 (t,x) = timeJetWithin (B ×ˢ univ) g 1 (t,x))
    (x : ℝ) :
    fderivWithin ℝ f (A ×ˢ univ) (t,x) = fderivWithin ℝ g (B ×ˢ univ) (t,x) := by
  have slice : HasDerivAt (fun y : ℝ => (t,y)) (0,1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  have fD := (hf.differentiableOn (by simp) (t,x) ⟨htA,mem_univ _⟩).hasFDerivWithinAt
  have gD := (hg.differentiableOn (by simp) (t,x) ⟨htB,mem_univ _⟩).hasFDerivWithinAt
  have fY := fD.comp_hasDerivAt x slice (Eventually.of_forall fun y => ⟨htA,mem_univ y⟩)
  have gY := gD.comp_hasDerivAt x slice (Eventually.of_forall fun y => ⟨htB,mem_univ y⟩)
  have hy : fderivWithin ℝ f (A ×ˢ univ) (t,x) (0,1) =
      fderivWithin ℝ g (B ×ˢ univ) (t,x) (0,1) := by
    have eq : (fun y => f (t,y)) = fun y => g (t,y) := funext hv
    have h₁ := fY.deriv
    have h₂ := gY.deriv
    rw [show (f ∘ fun y => (t,y)) = fun y => g (t,y) from eq] at h₁
    exact h₁.symm.trans h₂
  apply ContinuousLinearMap.ext
  intro w
  have e : w = w.1 • ((1,0) : ℝ × ℝ) + w.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [e]
  conv_rhs => rw [e]
  simp only [map_add, map_smul, hy]
  rw [show fderivWithin ℝ f (A ×ˢ univ) (t,x) (1,0) =
      fderivWithin ℝ g (B ×ˢ univ) (t,x) (1,0) from hd x]

private def glueTimeCylinders (T : ℝ) (fL f fR : ℝ × ℝ → E) (w : ℝ × ℝ) : E :=
  if w.1 < 0 then fL w else if T < w.1 then fR w else f w

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem glueTimeCylinders_eqOn {T : ℝ} (hT : 0 < T) {fL f fR : ℝ × ℝ → E}
    (hL : ∀ x, fL (0,x) = f (0,x)) (hR : ∀ x, f (T,x) = fR (T,x)) :
    EqOn (glueTimeCylinders T fL f fR) fL (Iic 0 ×ˢ univ) ∧
    EqOn (glueTimeCylinders T fL f fR) f (Icc 0 T ×ˢ univ) ∧
    EqOn (glueTimeCylinders T fL f fR) fR (Ici T ×ˢ univ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨t,x⟩ ht
    have h : t ≤ 0 := ht.1
    rcases lt_or_eq_of_le h with h | rfl
    · simp [glueTimeCylinders, h]
    · simpa [glueTimeCylinders, not_lt_of_gt hT] using (hL x).symm
  · intro ⟨t,x⟩ ht
    have h : 0 ≤ t ∧ t ≤ T := ht.1
    simp [glueTimeCylinders, not_lt_of_ge h.1, not_lt_of_ge h.2]
  · intro ⟨t,x⟩ ht
    have h : T ≤ t := ht.1
    have h₀ : ¬ t < 0 := not_lt_of_ge (hT.le.trans h)
    rcases lt_or_eq_of_le h with h | rfl
    · simp [glueTimeCylinders, h, h₀]
    · simpa [glueTimeCylinders, h₀] using hR x

private theorem three_time_cylinders_cover (T : ℝ) :
    (Iic 0 ×ˢ (univ : Set ℝ)) ∪ (Icc 0 T ×ˢ univ) ∪ (Ici T ×ˢ univ) = univ := by
  refine eq_univ_of_forall fun w => ?_
  rcases le_or_gt w.1 0 with h | h
  · exact Or.inl (Or.inl ⟨h,mem_univ _⟩)
  · rcases le_or_gt w.1 T with h' | h'
    · exact Or.inl (Or.inr ⟨⟨h.le,h'⟩,mem_univ _⟩)
    · exact Or.inr ⟨h'.le,mem_univ _⟩

set_option maxHeartbeats 450000 in
private theorem contDiff_glueTimeCylinders_nat (n : ℕ) {T : ℝ} (hT : 0 < T)
    {fL f fR : ℝ × ℝ → E} (cL : ContDiffOn ℝ ∞ fL (Iic 0 ×ˢ univ))
    (c : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) (cR : ContDiffOn ℝ ∞ fR (Ici T ×ˢ univ))
    (hL : ∀ k x, timeJetWithin (Iic 0 ×ˢ univ) fL k (0,x) =
      timeJetWithin (Icc 0 T ×ˢ univ) f k (0,x))
    (hR : ∀ k x, timeJetWithin (Icc 0 T ×ˢ univ) f k (T,x) =
      timeJetWithin (Ici T ×ˢ univ) fR k (T,x)) :
    ContDiff ℝ n (glueTimeCylinders T fL f fR) := by
  let A : Set (ℝ × ℝ) := Iic 0 ×ˢ univ
  let B : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ
  let C : Set (ℝ × ℝ) := Ici T ×ˢ univ
  have zA : IsClosed A := isClosed_Iic.prod isClosed_univ
  have zB : IsClosed B := isClosed_Icc.prod isClosed_univ
  have zC : IsClosed C := isClosed_Ici.prod isClosed_univ
  have uA : UniqueDiffOn ℝ A := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have uB : UniqueDiffOn ℝ B := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have uC : UniqueDiffOn ℝ C := (uniqueDiffOn_Ici T).prod uniqueDiffOn_univ
  have aA : A ⊆ closure (interior A) := by simp [A, interior_prod_eq, closure_prod_eq]
  have aB : B ⊆ closure (interior B) := by simp [B, interior_prod_eq, closure_prod_eq, closure_Ioo hT.ne]
  have aC : C ⊆ closure (interior C) := by simp [C, interior_prod_eq, closure_prod_eq]
  induction n generalizing E with
  | zero =>
      obtain ⟨eL,e,eR⟩ := glueTimeCylinders_eqOn hT (hL 0) (hR 0)
      have hd := ((cL.continuousOn.congr eL).union_of_isClosed (c.continuousOn.congr e) zA zB)
        |>.union_of_isClosed (cR.continuousOn.congr eR) (zA.union zB) zC
      exact contDiff_zero.2 (continuousOn_univ.1 ((three_time_cylinders_cover T) ▸ hd))
  | succ n ih =>
      let G := glueTimeCylinders T fL f fR
      let dL := fderivWithin ℝ fL A
      let d := fderivWithin ℝ f B
      let dR := fderivWithin ℝ fR C
      let D := glueTimeCylinders T dL d dR
      have eL₁ : ∀ x, dL (0,x) = d (0,x) :=
        fderivWithin_eq_of_timeJetWithin_eq cL c self_mem_Iic (left_mem_Icc.2 hT.le) (hL 0) (hL 1)
      have eR₁ : ∀ x, d (T,x) = dR (T,x) :=
        fderivWithin_eq_of_timeJetWithin_eq c cR (right_mem_Icc.2 hT.le) self_mem_Ici (hR 0) (hR 1)
      obtain ⟨eL,e,eR⟩ := glueTimeCylinders_eqOn hT (hL 0) (hR 0)
      obtain ⟨dEL,dE,dER⟩ := glueTimeCylinders_eqOn hT eL₁ eR₁
      have hWithin {U : Set (ℝ × ℝ)} (hU : IsClosed U) {F : ℝ × ℝ → E}
          (cF : ContDiffOn ℝ ∞ F U) (eF : EqOn G F U) (eD : EqOn D (fderivWithin ℝ F U) U)
          (w : ℝ × ℝ) : HasFDerivWithinAt G (D w) U w := by
        by_cases hw : w ∈ U
        · rw [eD hw]
          exact ((cF.differentiableOn (by simp) w hw).hasFDerivWithinAt).congr eF (eF hw)
        · exact HasFDerivWithinAt.of_notMem_closure (by simpa [hU.closure_eq] using hw)
      have hDer (w : ℝ × ℝ) : HasFDerivAt G (D w) w := by
        have h := ((hWithin zA cL eL dEL w).union (hWithin zB c e dE w)).union (hWithin zC cR eR dER w)
        change HasFDerivWithinAt G (D w) (A ∪ B ∪ C) w at h
        rw [show A ∪ B ∪ C = univ from three_time_cylinders_cover T, hasFDerivWithinAt_univ] at h
        exact h
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun w => (hDer w).differentiableAt, by simp, ?_⟩
      change ContDiff ℝ n (fderiv ℝ G)
      rw [show fderiv ℝ G = D from funext fun w => (hDer w).fderiv]
      apply ih (cL.fderivWithin (m := ∞) uA (by simp))
        (c.fderivWithin (m := ∞) uB (by simp)) (cR.fderivWithin (m := ∞) uC (by simp))
      · intro k x
        rw [timeJetWithin_fderivWithin uA aA cL k (show (0,x) ∈ A from ⟨self_mem_Iic,mem_univ _⟩),
          timeJetWithin_fderivWithin uB aB c k (show (0,x) ∈ B from ⟨left_mem_Icc.2 hT.le,mem_univ _⟩)]
        exact fderivWithin_eq_of_timeJetWithin_eq
          (timeJetWithin_contDiffOn uA cL k) (timeJetWithin_contDiffOn uB c k)
          self_mem_Iic (left_mem_Icc.2 hT.le) (hL k) (hL (k+1)) x
      · intro k x
        rw [timeJetWithin_fderivWithin uB aB c k (show (T,x) ∈ B from ⟨right_mem_Icc.2 hT.le,mem_univ _⟩),
          timeJetWithin_fderivWithin uC aC cR k (show (T,x) ∈ C from ⟨self_mem_Ici,mem_univ _⟩)]
        exact fderivWithin_eq_of_timeJetWithin_eq
          (timeJetWithin_contDiffOn uB c k) (timeJetWithin_contDiffOn uC cR k)
          (right_mem_Icc.2 hT.le) self_mem_Ici (hR k) (hR (k+1)) x

/-- Smooth pieces on the left half-cylinder, middle cylinder and right
half-cylinder glue to a globally smooth map when their normal jets agree. -/
theorem exists_contDiff_glue_time_cylinders {T : ℝ} (hT : 0 < T)
    {fL f fR : ℝ × ℝ → E} (cL : ContDiffOn ℝ ∞ fL (Iic 0 ×ˢ univ))
    (c : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) (cR : ContDiffOn ℝ ∞ fR (Ici T ×ˢ univ))
    (hL : ∀ k x, timeJetWithin (Iic 0 ×ˢ univ) fL k (0,x) =
      timeJetWithin (Icc 0 T ×ˢ univ) f k (0,x))
    (hR : ∀ k x, timeJetWithin (Icc 0 T ×ˢ univ) f k (T,x) =
      timeJetWithin (Ici T ×ˢ univ) fR k (T,x)) :
    ∃ G : ℝ × ℝ → E, ContDiff ℝ ∞ G ∧ EqOn G fL (Iic 0 ×ˢ univ) ∧
      EqOn G f (Icc 0 T ×ˢ univ) ∧ EqOn G fR (Ici T ×ˢ univ) := by
  exact ⟨glueTimeCylinders T fL f fR,
    contDiff_infty.2 (fun n => contDiff_glueTimeCylinders_nat n hT cL c cR hL hR),
    glueTimeCylinders_eqOn hT (hL 0) (hR 0)⟩

end LSV
