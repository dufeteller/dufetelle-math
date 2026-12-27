/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FiniteExistence

/-!
# Ambient tests and the three conditional currents

There is no support condition relative to the open interval. The columns
need not be bounded. Their products with the corresponding densities are
controlled by a single integrable function.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}

structure PlaneTest (d : Model) where
  φ : smoothCompactTests

namespace PlaneTest
variable (f : PlaneTest d)

def diff (v : ℝ × ℝ) : PlaneTest d where
  φ := ⟨smoothTestDerivative v f.φ,
    (f.φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const,
    f.φ.property.2.fderiv_apply ℝ v⟩

def dx := f.diff (1,0)
def dy := f.diff (0,1)

def bounded : (ℝ × ℝ) →ᵇ ℝ := by
  let b := f.φ.property.2.exists_bound_of_continuous f.φ.property.1.continuous
  refine BoundedContinuousFunction.mkOfBound ⟨f.φ,f.φ.property.1.continuous⟩
    (b.choose+b.choose) fun x y => ?_
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (b.choose_spec x) (b.choose_spec y))

theorem bounded_apply (z : ℝ × ℝ) : f.bounded z = f.φ z := rfl

def col (f : PlaneTest d) : FluxKind → Point → ℝ
  | .physical => fun w => d.b w * f.dy.φ w.2 + d.eta w^2/2 * f.dy.dy.φ w.2
  | .calibrated => fun w => d.a (w.1,w.2.1)/2 * f.dx.dx.φ w.2 +
      -(d.a (w.1,w.2.1)/2) * f.dx.φ w.2
  | .mixed => fun w => d.rho w * d.eta w * sqrt (d.a (w.1,w.2.1)) * f.dx.dy.φ w.2

theorem col_measurable (j : FluxKind) : Measurable (f.col j) := by
  have ma : Measurable (fun z : Point => d.a (z.1,z.2.1)) :=
    d.ma.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h (g : PlaneTest d) : Measurable (fun w : Point => g.φ w.2) :=
    g.φ.property.1.continuous.measurable.comp measurable_snd
  cases j with
  | physical => exact (d.mb.mul (h _)).add (((d.meta'.pow_const 2).div_const _).mul (h _))
  | calibrated => exact ((ma.div_const _).mul (h _)).add ((ma.div_const _).neg.mul (h _))
  | mixed => exact ((d.mrho.mul d.meta').mul (continuous_sqrt.measurable.comp ma)).mul (h _)

end PlaneTest

def InteriorTest.ambient (f : InteriorTest d) : PlaneTest d := ⟨f.φ⟩

namespace Fibre
variable (f : Fibre P)

def planeAction (φ : PlaneTest d) (x y : ℝ) :=
  f.variance x y / 2 * (φ.dx.dx.φ (x,y) - φ.dx.φ (x,y)) +
  d.b (f.t,x,y) * φ.dy.φ (x,y) +
  d.eta (f.t,x,y)^2 / 2 * φ.dy.dy.φ (x,y) +
  d.rho (f.t,x,y) * d.eta (f.t,x,y) * sqrt (f.variance x y) * φ.dx.dy.φ (x,y)

theorem plane_identity (φ : PlaneTest d) (A : Target d) (x y : ℝ) :
    f.u y * f.planeAction φ x y =
      (φ.col .physical) (f.t,x,y) * f.flux x .physical y +
      (φ.col .calibrated) (f.t,x,y) * f.flux x .calibrated y +
      (φ.col .mixed) (f.t,x,y) * f.flux x .mixed y := by
  rw [f.flux_mix]
  change f.u y * f.planeAction φ x y =
    (d.b (f.t,x,y) * φ.dy.φ (x,y) + d.eta (f.t,x,y)^2/2 * φ.dy.dy.φ (x,y)) * f.u y +
    (d.a (f.t,x)/2 * φ.dx.dx.φ (x,y) + -(d.a (f.t,x)/2) * φ.dx.φ (x,y)) *
      (f.u y * d.weight f.t x f.law y) +
    d.rho (f.t,x,y) * d.eta (f.t,x,y) * sqrt (d.a (f.t,x)) * φ.dx.dy.φ (x,y) *
      (f.u y * sqrt (d.weight f.t x f.law y))
  have ha := A.amin_pos.trans_le (A.bounds _ f.ht x).1
  unfold planeAction variance
  rw [sqrt_mul ha.le]
  ring

end Fibre

variable {ι : Type*} [Fintype ι]

def Window.planeRhs (W : Window P ι) (Q : ℝ → ProbabilityMeasure ℝ)
    (φ : ι → PlaneTest d) (s : ℝ) (θ : ι → ℝ) (i : ι) :=
  ∫ x, ∫ y, ((W.family s).fibre θ x).planeAction (φ i) x y
    ∂((W.family s).fibre θ x).law ∂(Q s : Measure ℝ)

def planeInitial (μ : ProbabilityMeasure (ℝ × ℝ)) (φ : ι → PlaneTest d) (i : ι) :=
  ∫ z, (φ i).φ z ∂(μ : Measure (ℝ × ℝ))

theorem Bounds.linear_R (B : Bounds P D) (w : Point) (hw : w ∈ d.domain) :
    |d.b w| + d.eta w^2 ≤ (1+2*B.C)*P.R (w.1,w.2.2) := by
  have hr := P.R_pos hw.1 hw.2
  have hc := mul_pos B.positive hr
  rcases le_total (|d.b w| + d.eta w^2) 1 with h|h
  · linarith only [h,hc,P.one_le hw.1 hw.2,P.upper _ hw.1 _ hw.2]
  exact ((self_le_rpow_of_one_le h B.one_lt.le).trans (B.growth _ hw.1 _ _ hw.2 _ hw.2)).trans
    (by linarith)

end
end LSV.Interval
