/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalCylinderRegularity

/-! The one-sided time jets of a smooth coefficient on a closed
cylinder. The boundary jet data remain smooth and periodic in price. -/

open Set Filter
open scoped ContDiff

noncomputable section

namespace LSV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Successive derivatives in the time direction, taken within the given set. -/
def timeJetWithin (s : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) : ℕ → ℝ × ℝ → E
  | 0 => f
  | n+1 => fun w => fderivWithin ℝ (timeJetWithin s f n) s w (1,0)

theorem timeJetWithin_contDiffOn {s : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ s)
    {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) :
    ContDiffOn ℝ ∞ (timeJetWithin s f n) s := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (ih.fderivWithin hs (by simp)).clm_apply contDiffOn_const

/-- Apply the derivative within the original time cylinder in the
time direction, including the one-sided derivatives at its boundaries. -/
def closedCylinderTimeJet (T : ℝ) (f : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ :=
  timeJetWithin (Icc 0 T ×ˢ univ) f

theorem closedCylinderTimeJet_contDiffOn {T : ℝ} (hT : 0 < T)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) (n : ℕ) :
    ContDiffOn ℝ ∞ (closedCylinderTimeJet T f n) (Icc 0 T ×ˢ univ) :=
  timeJetWithin_contDiffOn ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hf n

theorem closedCylinderTimeJet_time_derivative {T : ℝ} (hT : 0 < T)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ))
    (n : ℕ) (t : ℝ) (ht : t∈Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s => closedCylinderTimeJet T f n (s,x))
      (closedCylinderTimeJet T f (n+1) (t,x)) (Icc 0 T) t := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set ℝ)
  have hc := closedCylinderTimeJet_contDiffOn hT hf n
  have hm : (t,x) ∈ S := ⟨ht,mem_univ _⟩
  have hd := (hc.differentiableOn (by simp) _ hm).hasFDerivWithinAt
  have H : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) (Icc 0 T) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
  have Hg : MapsTo (fun s : ℝ => (s,x)) (Icc 0 T) S := fun _ hw => ⟨hw,mem_univ _⟩
  exact hd.comp_hasDerivWithinAt t H Hg

theorem closedCylinderTimeJet_smooth_space {T : ℝ} (hT : 0 < T)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ))
    (n : ℕ) (t : ℝ) (ht : t∈Icc 0 T) :
    ContDiff ℝ ∞ (fun x => closedCylinderTimeJet T f n (t,x)) := by
  let g : ℝ → ℝ × ℝ := fun x => (t,x)
  have cg : ContDiff ℝ ∞ g := contDiff_const.prodMk contDiff_id
  have hg (x : ℝ) : g x ∈ Icc 0 T ×ˢ (univ : Set ℝ) := ⟨ht,mem_univ _⟩
  exact (closedCylinderTimeJet_contDiffOn hT hf n).comp_contDiff cg hg

/-- The time derivatives, including the two boundary jets, inherit
the original spatial period. -/
theorem closedCylinderTimeJet_periodic {T L : ℝ} (hT : 0 < T)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ))
    (hp : ∀ t∈Icc 0 T, Function.Periodic (fun x => f (t,x)) L) (n : ℕ) :
    ∀ t∈Icc 0 T, Function.Periodic (fun x => closedCylinderTimeJet T f n (t,x)) L := by
  induction n with
  | zero => exact hp
  | succ n ih =>
      intro t ht x
      have h₁ := closedCylinderTimeJet_time_derivative hT hf n t ht x
      have h₂ := closedCylinderTimeJet_time_derivative hT hf n t ht (x+L)
      have hd := uniqueDiffOn_Icc hT t ht
      have h₃ : HasDerivWithinAt (fun s => closedCylinderTimeJet T f n (s,x+L))
          (closedCylinderTimeJet T f (n+1) (t,x)) (Icc 0 T) t :=
        h₁.congr_of_mem (fun s hs => ih s hs x) ht
      exact (h₂.derivWithin hd).symm.trans (h₃.derivWithin hd)

end LSV
