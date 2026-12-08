import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith

/-! A differentiability obstruction from fixed nonlinear profiles on shrinking rays. -/

open Set Filter
open scoped Topology

namespace DufetelleMath.Analysis

/-- A common nonlinear scalar profile along shrinking, admissible directions
obstructs a Fréchet derivative when the image directions stay comparable in norm. -/
theorem not_hasFDerivWithinAt_of_rayProfiles
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (a : E) (s : Set E) (x : ℕ → E) (y : ℕ → F) (g : ℝ → ℝ) (g' C : ℝ)
    (hC : 0 < C) (hx : Tendsto x atTop (𝓝 0))
    (hnorm : ∀ n, 0 < ‖x n‖ ∧ ‖x n‖ ≤ C * ‖y n‖)
    (hmem : ∀ n t, t ∈ Icc (-1 : ℝ) 1 → a + t • x n ∈ s)
    (hprofile : ∀ n t, t ∈ Icc (-1 : ℝ) 1 → f (a + t • x n) = f a + g t • y n)
    (hg : HasDerivAt g g' 0) (hgap : g 1 ≠ g') :
    ¬ ∃ d : E →L[ℝ] F, HasFDerivWithinAt f d s a := by
  rintro ⟨d, hd⟩
  have hI : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Icc (-1 : ℝ) 1 := Icc_mem_nhds (by norm_num) (by norm_num)
  have hderiv (n : ℕ) : d (x n) = g' • y n := by
    have hray : HasDerivAt (fun t : ℝ => a + t • x n) (x n) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (x n)).const_add a
    have hp : HasDerivAt (fun t : ℝ => f (a + t • x n)) (d (x n)) 0 :=
      hd.comp_hasDerivAt_of_eq 0 hray (hI.mono (hmem n)) (by simp)
    have hprofile' : HasDerivAt (fun t : ℝ => f a + g t • y n) (g' • y n) 0 :=
      (hg.smul_const (y n)).const_add (f a)
    exact hp.unique (hprofile'.congr_of_eventuallyEq (hI.mono (hprofile n)))
  have hT : Tendsto (fun n => a + x n) atTop (𝓝[s] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [add_zero] using (tendsto_const_nhds (x := a)).add hx
    · exact Eventually.of_forall fun n => by simpa using hmem n 1 ⟨by norm_num, le_rfl⟩
  have hpos : 0 < |g 1 - g'| := abs_pos.mpr (sub_ne_zero.mpr hgap)
  let ε := |g 1 - g'| / (2 * C)
  have he : 0 < ε := div_pos hpos (mul_pos (by norm_num) hC)
  have hε := (Asymptotics.isLittleO_iff.mp hd.isLittleO) he
  obtain ⟨n, hn⟩ := (hT.eventually hε).exists
  have hfn : f (a + x n) = f a + g 1 • y n := by simpa using hprofile n 1 ⟨by norm_num, le_rfl⟩
  have hn' : |g 1 - g'| * ‖y n‖ ≤ ε * ‖x n‖ := by
    simpa only [hfn, add_sub_cancel_left, hderiv n, ← sub_smul, norm_smul, Real.norm_eq_abs] using hn
  have hy : 0 < ‖y n‖ := by
    by_contra! he'
    exact (not_le_of_gt (hnorm n).1) ((hnorm n).2.trans (mul_nonpos_of_nonneg_of_nonpos hC.le he'))
  have hcalc : ε * (C * ‖y n‖) = (|g 1 - g'| / 2) * ‖y n‖ := by
    dsimp [ε]
    field_simp [hC.ne']
  have hcontra := hn'.trans (mul_le_mul_of_nonneg_left (hnorm n).2 he.le)
  rw [hcalc] at hcontra
  nlinarith [mul_pos hpos hy]

end DufetelleMath.Analysis
