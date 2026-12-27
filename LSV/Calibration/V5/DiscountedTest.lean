/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.WeakSolution

/-!
# Discounted Lyapunov tests at a deterministic date
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}

open LSV.Interval (Profile UpperCut primitive plateauTest)

namespace Potential

def discounted (P : Potential d) (w : ℝ × ℝ) := exp (-P.C*w.1)*P.U w
def discountedT (P : Potential d) (w : ℝ × ℝ) := exp (-P.C*w.1)*(P.Ut w-P.C*P.U w)
def discountedY (P : Potential d) (w : ℝ × ℝ) := exp (-P.C*w.1)*P.Uy w
def discountedYY (P : Potential d) (w : ℝ × ℝ) := exp (-P.C*w.1)*P.Uyy w

variable (P) {t y : ℝ}

theorem discounted_derivatives (ht : t ∈ Icc 0 d.T) (hy : y ∈ d.I) :
    HasDerivWithinAt (fun s => P.discounted (s,y)) (P.discountedT (t,y)) (Icc 0 d.T) t ∧
    HasDerivAt (fun z => P.discounted (t,z)) (P.discountedY (t,y)) y ∧
    HasDerivAt (fun z => P.discountedY (t,z)) (P.discountedYY (t,y)) y := by
  refine ⟨?_,(P.dy t ht y hy).const_mul (exp (-P.C*t)),(P.dyy t ht y hy).const_mul (exp (-P.C*t))⟩
  convert (((hasDerivAt_id' t).const_mul (-P.C)).exp.hasDerivWithinAt.mul
    (P.dt t ht y hy)) using 1
  · rfl
  unfold discountedT
  ring

theorem discounted_pos (ht : t ∈ Icc 0 d.T) (hy : y ∈ d.I) :
    0 < P.discounted (t,y) := mul_pos (exp_pos _) (P.positive_U ht hy)

end Potential

theorem discounted_realization (L : UpperCut) (P : Potential d) :
    ∃ J : BarrierTest d, ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      J.u (t,y) = L.f (P.discounted (t,y)) ∧
      J.ut (t,y) = L.g (P.discounted (t,y)) * P.discountedT (t,y) ∧
      J.uy (t,y) = L.g (P.discounted (t,y)) * P.discountedY (t,y) ∧
      J.uyy (t,y) = L.h (P.discounted (t,y)) * P.discountedY (t,y) * P.discountedY (t,y) +
        L.g (P.discounted (t,y)) * P.discountedYY (t,y) := by
  obtain ⟨K,hk,hi,hl⟩ := P.proper (L.N*exp (P.C*d.T))
  have hz (t : ℝ) (ht : t ∈ Icc 0 d.T) (y : ℝ) (hy : y ∈ d.I) (ha : y ∉ K) :
      L.N < P.discounted (t,y) := by
    by_contra! h
    apply ha
    apply hl t ht y hy
    have hu : 0 < L.N := (P.discounted_pos ht hy).trans_le h
    rw [Potential.discounted,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at h
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 P.C_pos.le)) hu.le)
  have cu : ContinuousOn P.U d.scalarModel.strip := P.continuous _ (by simp)
  have ct : ContinuousOn P.Ut d.scalarModel.strip := P.continuous _ (by simp)
  have cy : ContinuousOn P.Uy d.scalarModel.strip := P.continuous _ (by simp)
  have ce : ContinuousOn P.Uyy d.scalarModel.strip := P.continuous _ (by simp)
  have cd : ContinuousOn (fun w : ℝ × ℝ => exp (-P.C*w.1)) d.scalarModel.strip := by fun_prop
  have cp : ContinuousOn P.discounted d.scalarModel.strip := cd.mul cu
  have cpt : ContinuousOn P.discountedT d.scalarModel.strip :=
    cd.mul (ct.sub (continuousOn_const.mul cu))
  have cpy : ContinuousOn P.discountedY d.scalarModel.strip := cd.mul cy
  have cpyy : ContinuousOn P.discountedYY d.scalarModel.strip := cd.mul ce
  have cf : Continuous L.f := continuous_iff_continuousAt.mpr fun s => (L.df s).continuousAt
  have cg : Continuous L.g := continuous_iff_continuousAt.mpr fun s => (L.dg s).continuousAt
  let u := fun z => L.f (P.discounted z)
  let ut := fun z => L.g (P.discounted z) * P.discountedT z
  let uy := fun z => L.g (P.discounted z) * P.discountedY z
  let uyy := fun z => L.h (P.discounted z) * P.discountedY z * P.discountedY z + L.g (P.discounted z) * P.discountedYY z
  have hf : Profile d.scalarModel K (d.scalarModel.fill u) := d.scalarModel.fill_profile hk hi (cf.comp_continuousOn cp)
    (fun t ht y hy ha => L.zero _ (hz t ht y hy ha))
  have ht' : Profile d.scalarModel K (d.scalarModel.fill ut) := by
    apply d.scalarModel.fill_profile hk hi ((cg.comp_continuousOn cp).mul cpt)
    intro t ht y hy ha
    exact mul_eq_zero_of_left (L.vanish (hz t ht y hy ha)).2.1 _
  have hy' : Profile d.scalarModel K (d.scalarModel.fill uy) := by
    apply d.scalarModel.fill_profile hk hi ((cg.comp_continuousOn cp).mul cpy)
    intro t ht y hy ha
    exact mul_eq_zero_of_left (L.vanish (hz t ht y hy ha)).2.1 _
  have he' : Profile d.scalarModel K (d.scalarModel.fill uyy) := by
    apply d.scalarModel.fill_profile hk hi ((((L.cont.comp_continuousOn cp).mul cpy).mul cpy).add
      ((cg.comp_continuousOn cp).mul cpyy))
    intro t ht y hy ha
    obtain ⟨_,hg,he⟩ := L.vanish (hz t ht y hy ha)
    change uyy (t,y) = 0
    simp only [uyy,hg,he,zero_mul,add_zero]
  have hdt : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      HasDerivWithinAt (fun s => u (s,y)) (ut (t,y)) (Icc 0 d.T) t :=
    fun t ht y hy => (L.df _).comp_hasDerivWithinAt t (P.discounted_derivatives ht hy).1
  have hdy : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      HasDerivAt (fun z => u (t,z)) (uy (t,y)) y :=
    fun t ht y hy => (L.df _).comp y (P.discounted_derivatives ht hy).2.1
  have hdy' : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      HasDerivAt (fun z => uy (t,z)) (uyy (t,y)) y := by
    intro t ht y hy
    obtain ⟨_,h₁,h₂⟩ := P.discounted_derivatives ht hy
    exact ((L.dg _).comp y h₁).mul h₂
  refine ⟨⟨K,hk,hi,_,_,_,_,hf,ht',hy',he',d.scalarModel.fill_time hdt,d.scalarModel.fill_space hk hi hf hy' hdy,
    d.scalarModel.fill_space hk hi hy' he' hdy'⟩,fun t ht y hy => ?_⟩
  exact ⟨d.scalarModel.fill_eq ht hy u,d.scalarModel.fill_eq ht hy ut,d.scalarModel.fill_eq ht hy uy,d.scalarModel.fill_eq ht hy uyy⟩


end
end LSV.Calibration.V5
