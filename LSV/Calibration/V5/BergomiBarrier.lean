/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.BergomiTheorem
import LSV.Calibration.V5.DiscountedMoment

/-!
# Testing nonnegative supersolutions of the Ornstein–Uhlenbeck equation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section

open LSV.Interval (Point Cylinder Profile UpperCut cutoff cutoff_antitone primitive primitive_bounds plateauTest)
open LSV.Interval.Clock (Paths)
open ProbabilityTheory
namespace Bergomi
variable {H : Inputs} {s t x y a b r c l : ℝ}


structure Barrier (H : Inputs) where
  u : ℝ × ℝ → ℝ
  ut : ℝ × ℝ → ℝ
  uy : ℝ × ℝ → ℝ
  uyy : ℝ × ℝ → ℝ
  cu : Continuous u
  ct : Continuous ut
  cy : Continuous uy
  ce : Continuous uyy
  dt : ∀ t y, HasDerivAt (fun s => u (s,y)) (ut (t,y)) t
  dy : ∀ t y, HasDerivAt (fun z => u (t,z)) (uy (t,y)) y
  dyy : ∀ t y, HasDerivAt (fun z => uy (t,z)) (uyy (t,y)) y
  nonneg : ∀ t ∈ Icc 0 H.T, ∀ y, 0 ≤ u (t,y)
  proper : ∀ M, ∃ K : Set ℝ, IsCompact K ∧
    ∀ t ∈ Icc 0 H.T, ∀ y, u (t,y) ≤ M → y ∈ K
  rate : ∀ t ∈ Icc 0 H.T, ∀ y, ut (t,y) + (-H.κ*y)*uy (t,y) + uyy (t,y)/2 ≤ 0

namespace Barrier
variable (G : Barrier H)

theorem test (n : ℕ) :
    ∃ J : BarrierTest (data H),
      (∀ t y, J.u (t,y) = primitive n (G.u (t,y)) - primitive n (n+1)) ∧
      ∀ w ∈ (data H).domain, J.rate w ≤ 0 := by
  let L := plateauTest n
  obtain ⟨K,hk,hK⟩ := G.proper L.N
  have ha (t : ℝ) (ht : t ∈ Icc 0 H.T) (y : ℝ) (hy : y ∉ K) :
      L.N < G.u (t,y) := lt_of_not_ge (fun hh => hy (hK t ht y hh))
  have cf : Continuous L.f := continuous_iff_continuousAt.mpr fun s => (L.df s).continuousAt
  have cg : Continuous L.g := continuous_iff_continuousAt.mpr fun s => (L.dg s).continuousAt
  let u := fun z => L.f (G.u z)
  let ut := fun z => L.g (G.u z)*G.ut z
  let uy := fun z => L.g (G.u z)*G.uy z
  let uyy := fun z => L.h (G.u z)*G.uy z*G.uy z + L.g (G.u z)*G.uyy z
  have hu := cf.comp G.cu
  have ht := (cg.comp G.cu).mul G.ct
  have hy := (cg.comp G.cu).mul G.cy
  have he := (((L.cont.comp G.cu).mul G.cy).mul G.cy).add ((cg.comp G.cu).mul G.ce)
  refine ⟨⟨K,hk,subset_univ _,u,ut,uy,uyy,
    ⟨hu.measurable,hu.continuousOn,fun t h y hh => L.zero _ (ha t h y hh)⟩,
    ⟨ht.measurable,ht.continuousOn,fun t h y hh =>
      mul_eq_zero_of_left (L.vanish (ha t h y hh)).2.1 _⟩,
    ⟨hy.measurable,hy.continuousOn,fun t h y hh =>
      mul_eq_zero_of_left (L.vanish (ha t h y hh)).2.1 _⟩,
    ⟨he.measurable,he.continuousOn,fun t h y hh => ?_⟩,
    fun t _ y => ((L.df _).comp t (G.dt t y)).hasDerivWithinAt,
    fun t _ y => (L.df _).comp y (G.dy t y),
    fun t _ y => ((L.dg _).comp y (G.dy t y)).mul (G.dyy t y)⟩,
    fun _ _ => rfl,fun w hw => ?_⟩
  · obtain ⟨_,hg,he⟩ := L.vanish (ha t h y hh)
    simp only [uyy,hg,he,zero_mul,add_zero]
  · let z := (w.1,w.2.2)
    have h₁ : 0 ≤ cutoff n (G.u z) := Real.smoothTransition.nonneg _
    have h₂ : deriv (cutoff n) (G.u z) ≤ 0 := (cutoff_antitone n).deriv_nonpos
    have h₃ := mul_nonpos_of_nonpos_of_nonneg h₂ (sq_nonneg (G.uy z))
    have h₄ := mul_nonpos_of_nonneg_of_nonpos h₁ (G.rate w.1 hw.1 w.2.2)
    change ut z + (-H.κ*w.2.2)*uy z + (1:ℝ)^2/2*uyy z ≤ 0
    simp only [ut,uy,uyy,L,plateauTest,z] at *
    linarith only [h₃,h₄]

end Barrier

end Bergomi


end
end LSV.Calibration.V5
