import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-! Uniform time-grid certificate for a residual with a time-varying trial control. -/

open Set

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The residual at any time is bounded by the grid residual plus the
moduli for the target curve and the trial control, and the evolution of
the response with the instantaneous trial coefficient held fixed. -/
theorem curveResidual_le_of_timeGrid
    {ι E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {band : Set ℝ} (node : ι → ℝ) (market : ℝ → F) (trial : ℝ → E)
    (response : ℝ → E → F) {mesh residual marketMod trialMod controlLip timeLip : ℝ}
    (hCover : ∀ t ∈ band, ∃ i, node i ∈ band ∧ dist t (node i) ≤ mesh)
    (hNode : ∀ i, node i ∈ band → dist (market (node i)) (response (node i) (trial (node i))) ≤ residual)
    (hMarket : ∀ t u, t ∈ band → u ∈ band → dist t u ≤ mesh →
      dist (market t) (market u) ≤ marketMod)
    (hTrial : ∀ t u, t ∈ band → u ∈ band → dist t u ≤ mesh →
      dist (trial t) (trial u) ≤ trialMod)
    (hControl : ∀ t u, t ∈ band → u ∈ band →
      dist (response t (trial t)) (response t (trial u)) ≤ controlLip*dist (trial t) (trial u))
    (hTime : ∀ t u, t ∈ band → u ∈ band →
      dist (response t (trial u)) (response u (trial u)) ≤ timeLip*dist t u)
    (hControlLip : 0 ≤ controlLip) (hTimeLip : 0 ≤ timeLip)
    {t : ℝ} (ht : t ∈ band) :
    dist (market t) (response t (trial t)) ≤ residual+marketMod+controlLip*trialMod+timeLip*mesh := by
  obtain ⟨i,hi,hMesh⟩ := hCover t ht
  have h₁ := hMarket t (node i) ht hi hMesh
  have h₂ := hNode i hi
  have h₃ := (hTime t (node i) ht hi).trans (mul_le_mul_of_nonneg_left hMesh hTimeLip)
  rw [dist_comm] at h₃
  have h₄ := (hControl t (node i) ht hi).trans
    (mul_le_mul_of_nonneg_left (hTrial t (node i) ht hi hMesh) hControlLip)
  rw [dist_comm] at h₄
  have hT₁ := dist_triangle (market t) (market (node i)) (response (node i) (trial (node i)))
  have hT₂ := dist_triangle (market t) (response (node i) (trial (node i))) (response t (trial (node i)))
  have hT₃ := dist_triangle (market t) (response t (trial (node i))) (response t (trial t))
  linarith only [h₁,h₂,h₃,h₄,hT₁,hT₂,hT₃]

end DufetelleMath.Analysis
