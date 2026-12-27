/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.OpenComparison

/-!
# Pathwise comparison for a time-homogeneous factor on an open interval
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


/-- Local comparison uses regularity only in the open factor interval. -/
theorem local_of_smooth {b e r : ℝ → ℝ}
    (hb : ∀ t x y, d.b (t,x,y) = b y) (he : ∀ t x y, d.eta (t,x,y) = e y)
    (hr : ∀ t x y, d.rho (t,x,y) = r y)
    (hf : ContDiffOn ℝ 1 b d.I) (hg : ContDiffOn ℝ 1 e d.I)
    (hh : ContDiffOn ℝ 1 r d.I) : LocalFactorBounds d := by
  let g (y : ℝ) := e y * r y
  let k (y : ℝ) := e y * √(1-r y^2)
  have hc : ContDiffOn ℝ 1 g d.I := hg.mul hh
  have hp (y : ℝ) (hy : y ∈ d.I) : 0 < 1-r y^2 := by
    have hu := d.correlation _ (left_mem_Icc.mpr d.T_pos.le) 0 y hy
    rw [hr] at hu
    nlinarith [sq_abs (r y),abs_nonneg (r y)]
  have hd : ContDiffOn ℝ 1 k d.I :=
    hg.mul ((contDiffOn_const.sub (hh.pow 2)).sqrt (fun y hy => (hp y hy).ne'))
  intro K hk hsub
  have hu {f : ℝ → ℝ} (h : ContDiffOn ℝ 1 f d.I) :
      ∃ (B : ℝ) (L : ℝ≥0), (∀ y ∈ K, |f y| ≤ B) ∧ LipschitzOnWith L f K := by
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (h.continuousOn.mono hsub)
    obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
      ((h.locallyLipschitzOn (convex_iff_ordConnected.mpr d.interval)).mono hsub)
    exact ⟨B,L,hB,hL⟩
  obtain ⟨A,L,hA,hL⟩ := hu hf
  obtain ⟨B,M,hB,hM⟩ := hu hc
  obtain ⟨C,N,hC,hN⟩ := hu hd
  refine ⟨|A|+|B|+|C|,1+(L:ℝ)^2+(M:ℝ)^2+(N:ℝ)^2,by positivity,by positivity,?_⟩
  intro t _
  have hx (z : ℝ × ℝ) (hz : z.2 ∈ K) : d.factorRho (t,z) = r z.2 := by
    simp only [Data.factorRho,Data.anchored,show z.2 ∈ d.I from hsub hz,ite_true,hr]
  constructor
  · intro z hz
    change |d.b (t,0,z.2)| ≤ _ ∧ |d.eta (t,0,z.2)*d.factorRho (t,z)| ≤ _ ∧
      |d.eta (t,0,z.2)*√(1-d.factorRho (t,z)^2)| ≤ _
    rw [hb,he,hx z hz]
    change |b z.2| ≤ _ ∧ |g z.2| ≤ _ ∧ |k z.2| ≤ _
    refine ⟨?_,?_,?_⟩ <;> linarith [hA _ hz,hB _ hz,hC _ hz,
      le_abs_self A,le_abs_self B,le_abs_self C,abs_nonneg A,abs_nonneg B,abs_nonneg C]
  intro x y hx' hy
  change 2*(x.2-y.2)*(d.b (t,0,x.2)-d.b (t,0,y.2)) +
    ((d.eta (t,0,x.2)*d.factorRho (t,x)-d.eta (t,0,y.2)*d.factorRho (t,y))^2 +
    (d.eta (t,0,x.2)*√(1-d.factorRho (t,x)^2)-d.eta (t,0,y.2)*√(1-d.factorRho (t,y)^2))^2) ≤ _
  simp only [hb,he,hx x hx',hx y hy]
  have hdiff {f : ℝ → ℝ} {a : ℝ≥0} (ha : LipschitzOnWith a f K) :
      (f x.2-f y.2)^2 ≤ (a:ℝ)^2*(x.2-y.2)^2 := by
    have hl := ha.dist_le_mul x.2 hx' y.2 hy
    rw [Real.dist_eq,Real.dist_eq] at hl
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hl 2
  have h₁ := hdiff hM
  have h₂ := hdiff hN
  unfold g at h₁
  unfold k at h₂
  linarith only [h₁,h₂,hdiff hL,sq_nonneg (x.2-y.2-(b x.2-b y.2))]

end
end LSV.Calibration.V5
