/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SmoothCylinderGluing
import LSV.StrongExistence.SmoothPeriodicBoundarySeries

/-! A smooth periodic coefficient on the closed time cylinder extends
to all times without changing its slices or losing strict positivity. -/

open Set Filter
open scoped ContDiff

noncomputable section

namespace LSV

private theorem timeJetWithin_eq_univ {S : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ S)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    EqOn (timeJetWithin S f n) (timeJetWithin univ f n) S := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
      intro w hw
      have hs : ContDiff ℝ ∞ (timeJetWithin univ f n) :=
        contDiffOn_univ.1 (timeJetWithin_contDiffOn uniqueDiffOn_univ hf.contDiffOn n)
      change fderivWithin ℝ (timeJetWithin S f n) S w (1,0) =
        fderivWithin ℝ (timeJetWithin univ f n) univ w (1,0)
      rw [fderivWithin_congr' ih hw, fderivWithin_eq_fderiv (hu w hw)
        (hs.differentiable (by simp) w), fderivWithin_univ]

private theorem timeJetWithin_univ_eq_iteratedDeriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (t x : ℝ) :
    timeJetWithin univ f n (t,x) = iteratedDeriv n (fun s => f (s,x)) t := by
  induction n generalizing t with
  | zero => simp [timeJetWithin]
  | succ n ih =>
      let g := timeJetWithin univ f n
      have hg : ContDiff ℝ ∞ g :=
        contDiffOn_univ.1 (timeJetWithin_contDiffOn uniqueDiffOn_univ hf.contDiffOn n)
      have hd := (hg.differentiable (by simp) (t,x)).hasFDerivAt
      have h := hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
      have e : (fun s => g (s,x)) = iteratedDeriv n (fun s => f (s,x)) := funext ih
      change fderivWithin ℝ g univ (t,x) (1,0) = _
      rw [fderivWithin_univ, iteratedDeriv_succ, ← e]
      exact h.deriv.symm

/-- Smooth periodic data on a compact time cylinder have a globally
smooth extension periodic in the same price variable. -/
theorem exists_smooth_periodic_cylinder_extension {T L : ℝ} (hT : 0 < T) (hL : 0 < L)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ))
    (hp : ∀ t ∈ Icc 0 T, Function.Periodic (fun x => f (t,x)) L) :
    ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t, Function.Periodic (fun x => G (t,x)) L) ∧
      EqOn G f (Icc 0 T ×ˢ univ) := by
  obtain ⟨gL,cL,pL,jL⟩ := exists_smooth_periodic_prescribed_time_jets hL
    (fun k x => closedCylinderTimeJet T f k (0,x))
    (fun k => closedCylinderTimeJet_smooth_space hT hf k 0 (left_mem_Icc.2 hT.le))
    (fun k => closedCylinderTimeJet_periodic hT hf hp k 0 (left_mem_Icc.2 hT.le))
  obtain ⟨gR,cR,pR,jR⟩ := exists_smooth_periodic_prescribed_time_jets hL
    (fun k x => closedCylinderTimeJet T f k (T,x))
    (fun k => closedCylinderTimeJet_smooth_space hT hf k T (right_mem_Icc.2 hT.le))
    (fun k => closedCylinderTimeJet_periodic hT hf hp k T (right_mem_Icc.2 hT.le))
  let fR := fun w : ℝ × ℝ => gR (w.1-T,w.2)
  have cFR : ContDiff ℝ ∞ fR := cR.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have eL (k : ℕ) (x : ℝ) : timeJetWithin (Iic 0 ×ˢ univ) gL k (0,x) =
      closedCylinderTimeJet T f k (0,x) := by
    rw [timeJetWithin_eq_univ ((uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ) cL k
      (show (0,x) ∈ Iic 0 ×ˢ univ from ⟨self_mem_Iic,mem_univ _⟩),
      timeJetWithin_univ_eq_iteratedDeriv cL, jL]
  have eR (k : ℕ) (x : ℝ) : closedCylinderTimeJet T f k (T,x) =
      timeJetWithin (Ici T ×ˢ univ) fR k (T,x) := by
    rw [timeJetWithin_eq_univ ((uniqueDiffOn_Ici T).prod uniqueDiffOn_univ) cFR k
      (show (T,x) ∈ Ici T ×ˢ univ from ⟨self_mem_Ici,mem_univ _⟩),
      timeJetWithin_univ_eq_iteratedDeriv cFR]
    change _ = iteratedDeriv k (fun t => (fun r => gR (r,x)) (t-T)) T
    have e := congrFun (iteratedDeriv_comp_sub_const (f := fun r : ℝ => gR (r,x))
      (n := k) (s := T)) T
    exact (by simpa only [sub_self, jR] using e.symm)
  obtain ⟨G,cG,eqL,eqF,eqR⟩ := exists_contDiff_glue_time_cylinders hT cL.contDiffOn hf cFR.contDiffOn eL eR
  refine ⟨G,cG,?_,eqF⟩
  intro t x
  change G (t,x+L) = G (t,x)
  rcases le_or_gt t 0 with ht | ht
  · rw [eqL (show (t,x+L) ∈ Iic 0 ×ˢ univ from ⟨ht,mem_univ _⟩),
      eqL (show (t,x) ∈ Iic 0 ×ˢ univ from ⟨ht,mem_univ _⟩)]
    exact pL t x
  · rcases le_or_gt t T with ht' | ht'
    · have h : t ∈ Icc 0 T := ⟨ht.le,ht'⟩
      rw [eqF (show (t,x+L) ∈ Icc 0 T ×ˢ univ from ⟨h,mem_univ _⟩),
        eqF (show (t,x) ∈ Icc 0 T ×ˢ univ from ⟨h,mem_univ _⟩)]
      exact hp t h x
    · rw [eqR (show (t,x+L) ∈ Ici T ×ˢ univ from ⟨ht'.le,mem_univ _⟩),
        eqR (show (t,x) ∈ Ici T ×ˢ univ from ⟨ht'.le,mem_univ _⟩)]
      exact pR (t-T) x

/-- Extend the logarithm and exponentiate to preserve strict positivity.
The extension agrees on the entire original closed time cylinder. -/
theorem exists_positive_smooth_periodic_cylinder_extension {T L : ℝ} (hT : 0 < T) (hL : 0 < L)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ))
    (hp : ∀ t ∈ Icc 0 T, Function.Periodic (fun x => f (t,x)) L)
    (hpos : ∀ w ∈ Icc 0 T ×ˢ univ, 0 < f w) :
    ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t, Function.Periodic (fun x => G (t,x)) L) ∧
      (∀ w, 0 < G w) ∧ EqOn G f (Icc 0 T ×ˢ univ) := by
  obtain ⟨G,cG,pG,eG⟩ := exists_smooth_periodic_cylinder_extension hT hL
    (hf.log (fun w hw => (hpos w hw).ne'))
    (fun t ht x => congrArg Real.log (hp t ht x))
  exact ⟨fun w => Real.exp (G w), cG.exp, fun t x => congrArg Real.exp (pG t x),
    fun w => Real.exp_pos _, fun w hw => (congrArg Real.exp (eG hw)).trans (Real.exp_log (hpos w hw))⟩

end LSV
