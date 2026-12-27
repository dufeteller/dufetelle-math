/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ProfileExtension

/-!
# Compact profiles of the logarithmic potential

A scalar function vanishing above a level has both derivatives zero
there. Properness supplies one compact set for every time and for all
four fields. This construction will be used twice.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

structure UpperCut where
  f : ℝ → ℝ
  g : ℝ → ℝ
  h : ℝ → ℝ
  df : ∀ s, HasDerivAt f (g s) s
  dg : ∀ s, HasDerivAt g (h s) s
  cont : Continuous h
  N : ℝ
  zero : ∀ s, N < s → f s = 0

namespace UpperCut
variable (L : UpperCut)

theorem vanish {s : ℝ} (hs : L.N < s) : L.f s = 0 ∧ L.g s = 0 ∧ L.h s = 0 := by
  have hh (t : ℝ) (ht : L.N < t) : L.g t = 0 := by
    refine (L.df t).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds ht] with x hx
    exact L.zero x hx
  refine ⟨L.zero s hs,hh s hs,(L.dg s).unique
    ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq ?_)⟩
  filter_upwards [lt_mem_nhds hs] with x hx
  exact hh x hx

theorem realization (P : Potential d) :
    ∃ J : FactorTest d, ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      J.u (t,y) = L.f (P.phi (t,y)) ∧
      J.ut (t,y) = L.g (P.phi (t,y)) * (P.Ut (t,y) / P.U (t,y)) ∧
      J.uy (t,y) = L.g (P.phi (t,y)) * P.phiY (t,y) ∧
      J.uyy (t,y) = L.h (P.phi (t,y)) * P.phiY (t,y) * P.phiY (t,y) +
        L.g (P.phi (t,y)) * P.phiYY (t,y) := by
  obtain ⟨K,hk,hi,hl⟩ := P.proper (exp L.N)
  have hz (t : ℝ) (ht : t ∈ Icc 0 d.T) (y : ℝ) (hy : y ∈ d.I) (ha : y ∉ K) :
      L.N < P.phi (t,y) :=
    (Real.lt_log_iff_exp_lt (P.pos ht hy)).mpr (lt_of_not_ge fun h => ha (hl t ht y hy h))
  have cu : ContinuousOn P.U d.strip := P.continuous _ (by simp)
  have ct : ContinuousOn P.Ut d.strip := P.continuous _ (by simp)
  have cy : ContinuousOn P.Uy d.strip := P.continuous _ (by simp)
  have ce : ContinuousOn P.Uyy d.strip := P.continuous _ (by simp)
  have hpos : ∀ w ∈ d.strip, P.U w ≠ 0 := fun _ hw => (P.pos hw.1 hw.2).ne'
  have cp : ContinuousOn P.phi d.strip := cu.log hpos
  have cpy : ContinuousOn P.phiY d.strip := cy.div cu hpos
  have cpyy : ContinuousOn P.phiYY d.strip :=
    ((ce.mul cu).sub (cy.mul cy)).div (cu.pow 2) fun w hw => pow_ne_zero _ (hpos w hw)
  have cf : Continuous L.f := continuous_iff_continuousAt.mpr fun s => (L.df s).continuousAt
  have cg : Continuous L.g := continuous_iff_continuousAt.mpr fun s => (L.dg s).continuousAt
  let u := fun z => L.f (P.phi z)
  let ut := fun z => L.g (P.phi z) * (P.Ut z / P.U z)
  let uy := fun z => L.g (P.phi z) * P.phiY z
  let uyy := fun z => L.h (P.phi z) * P.phiY z * P.phiY z + L.g (P.phi z) * P.phiYY z
  have hf : Profile d K (d.fill u) := d.fill_profile hk hi (cf.comp_continuousOn cp)
    (fun t ht y hy ha => L.zero _ (hz t ht y hy ha))
  have ht' : Profile d K (d.fill ut) := by
    apply d.fill_profile hk hi ((cg.comp_continuousOn cp).mul (ct.div cu hpos))
    intro t ht y hy ha
    exact mul_eq_zero_of_left (L.vanish (hz t ht y hy ha)).2.1 _
  have hy' : Profile d K (d.fill uy) := by
    apply d.fill_profile hk hi ((cg.comp_continuousOn cp).mul cpy)
    intro t ht y hy ha
    exact mul_eq_zero_of_left (L.vanish (hz t ht y hy ha)).2.1 _
  have he' : Profile d K (d.fill uyy) := by
    apply d.fill_profile hk hi ((((L.cont.comp_continuousOn cp).mul cpy).mul cpy).add
      ((cg.comp_continuousOn cp).mul cpyy))
    intro t ht y hy ha
    obtain ⟨_,hg,he⟩ := L.vanish (hz t ht y hy ha)
    change uyy (t,y) = 0
    simp only [uyy,hg,he,zero_mul,add_zero]
  have hdt : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      HasDerivWithinAt (fun s => u (s,y)) (ut (t,y)) (Icc 0 d.T) t :=
    fun t ht y hy => (L.df _).comp_hasDerivWithinAt t (P.log_derivatives ht hy).1
  have hdy : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      HasDerivAt (fun z => u (t,z)) (uy (t,y)) y :=
    fun t ht y hy => (L.df _).comp y (P.log_derivatives ht hy).2.1
  have hdy' : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      HasDerivAt (fun z => uy (t,z)) (uyy (t,y)) y := by
    intro t ht y hy
    obtain ⟨_,h₁,h₂⟩ := P.log_derivatives ht hy
    exact ((L.dg _).comp y h₁).mul h₂
  refine ⟨⟨K,hk,hi,_,_,_,_,hf,ht',hy',he',d.fill_time hdt,d.fill_space hk hi hf hy' hdy,
    d.fill_space hk hi hy' he' hdy'⟩,fun t ht y hy => ?_⟩
  exact ⟨d.fill_eq ht hy u,d.fill_eq ht hy ut,d.fill_eq ht hy uy,d.fill_eq ht hy uyy⟩

end UpperCut
end
end LSV.Interval
