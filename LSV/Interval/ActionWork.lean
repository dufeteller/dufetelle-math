/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FibreLoss

/-!
# The work of the moment equations at fixed price

The test paired with the moment equations is the linear combination
with the actual finite parameter. Subtracting the potential from that
test, then putting its generator back, isolates the conditional scores.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}

def Potential.spatialDrift (P : Potential d) (t x y : ℝ) :=
  d.b (t,x,y) * P.Uy (t,y) + (1/2:ℝ) * (d.eta (t,x,y)^2 * P.Uyy (t,y))

theorem Potential.drift_slow (B : Bounds P D) {t : ℝ} (ht : t ∈ Icc 0 d.T) (x : ℝ) :
    P.Slow t (P.spatialDrift t x) :=
  ((B.basic_growth ht x).1.mul (Potential.Slow.Uy P ht)).add
    (((B.basic_growth ht x).2.1.mul (Potential.Slow.Uyy P ht)).const_mul ht _)

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d) (v : ι → ℝ)

def diagonalWork (x y : ℝ) :=
  d.b (A.t,x,y) * A.factorScore φ v x y +
    (1/2:ℝ) * (d.eta (A.t,x,y)^2 * A.factorSlope φ v x y)

def crossWork (x y : ℝ) :=
  d.rho (A.t,x,y) * d.eta (A.t,x,y) * sqrt ((A.fibre v x).variance x y) *
    testDy (testDx (potentialTest φ v A.scale)) (x,y)

def actionMean (x : ℝ) :=
  ∑ i, v i * ∫ y, (A.fibre v x).action (φ i) x y ∂(A.fibre v x).law

theorem work_slow (B : Bounds P D) (H : Target d) (x : ℝ) :
    P.Slow A.t (A.priceWork φ v x) ∧ P.Slow A.t (A.diagonalWork φ v x) ∧
    P.Slow A.t (A.crossWork φ v x) := by
  obtain ⟨hb,he,hη,_,hr⟩ := B.basic_growth A.ht x
  have hw := (A.fibre v x).slow_variance B x
  have hs := (A.fibre v x).slow_sqrt B H x
  have hv : P.Slow A.t (fun y => (A.fibre v x).variance x y / 2) := by
    simp only [div_eq_mul_inv]
    exact hw.mul (Potential.Slow.const P A.ht _)
  exact ⟨hv.mul ((Potential.Slow.test P A.ht _ x).sub (Potential.Slow.test P A.ht _ x)),
    (hb.mul (A.factorScore_slow φ v x)).add
      ((he.mul (A.factorSlope_slow φ v x)).const_mul A.ht _),
    ((hr.mul hη).mul hs).mul (Potential.Slow.test P A.ht _ x)⟩

private theorem combine (m : Fibre P) (x y : ℝ) :
    (∑ i, v i * m.action (φ i) x y) =
      m.variance x y/2 *
        ((∑ i, v i * (φ i).dx.dx.φ (x,y)) - ∑ i, v i * (φ i).dx.φ (x,y)) +
      d.b (m.t,x,y) * (∑ i, v i * (φ i).dy.φ (x,y)) +
      d.eta (m.t,x,y)^2/2 * (∑ i, v i * (φ i).dy.dy.φ (x,y)) +
      d.rho (m.t,x,y) * d.eta (m.t,x,y) * sqrt (m.variance x y) *
        ∑ i, v i * (φ i).dx.dy.φ (x,y) := by
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold Fibre.action; ring

theorem action_work (x y : ℝ) :
    (∑ i, v i * (A.fibre v x).action (φ i) x y) =
      A.scale * (A.priceWork φ v x y + A.diagonalWork φ v x y + A.crossWork φ v x y) +
      A.L * P.spatialDrift A.t x y := by
  have hdx : testDx (potentialTest φ v A.scale) =
      potentialTest (fun i => (φ i).dx) v A.scale :=
    Subtype.ext (funext (testDx_potential φ _ _))
  have hdy : testDy (potentialTest φ v A.scale) =
      potentialTest (fun i => (φ i).dy) v A.scale :=
    Subtype.ext (funext (testDy_potential φ _ _))
  have he : (A.fibre v x).t = A.t := rfl
  rw [combine φ v]
  simp only [he,priceWork,diagonalWork,crossWork,factorScore,factorSlope,
    Potential.spatialDrift,hdx,hdy,testDx_potential,testDy_potential,potentialTest_apply]
  have := A.scale_pos
  field_simp
  ring

theorem action_split (B : Bounds P D) (H : Target d) (x : ℝ) :
    A.actionMean φ v x = A.scale * (
        (∫ y, A.priceWork φ v x y ∂(A.fibre v x).law) +
        (∫ y, A.diagonalWork φ v x y ∂(A.fibre v x).law) +
        ∫ y, A.crossWork φ v x y ∂(A.fibre v x).law) +
      A.L * ∫ y, P.spatialDrift A.t x y ∂(A.fibre v x).law := by
  let f := A.fibre v x
  have hi (i : ι) := ((f.action_average (φ i) B H x).1).const_mul (v i)
  obtain ⟨hp,hd,hc⟩ := A.work_slow φ v B H x
  have hj := f.integrable_slow ((hp.add hd).add hc)
  have hk := f.integrable_slow (Potential.drift_slow B A.ht x)
  unfold actionMean
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_add (f.integrable_slow hp)
      (f.integrable_slow hd),← integral_add (f.integrable_slow (hp.add hd)) (f.integrable_slow hc),
    ← integral_const_mul,← integral_add (hj.const_mul _) (hk.const_mul _)]
  exact integral_congr_ae (ae_of_all _ (A.action_work φ v x))

end Family
end
end LSV.Interval
