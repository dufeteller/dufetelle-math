/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Loss
import LSV.Direct.WeightedFields
import LSV.Interval.FibreRate

/-!
# Conditional work of the generator

The tests in this calculation are defined on the entire plane.
-/

/-! ## Combining the derivatives of the finite tests -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d) (v : ι → ℝ)

def plane_diagonalWork (x y : ℝ) :=
  d.b (A.t,x,y) * A.plane_factorScore φ v x y +
    (1/2:ℝ) * (d.eta (A.t,x,y)^2 * A.plane_factorSlope φ v x y)

def plane_crossWork (x y : ℝ) :=
  d.rho (A.t,x,y) * d.eta (A.t,x,y) * sqrt ((A.fibre v x).variance x y) *
    testDy (testDx (plane_potentialTest φ v A.scale)) (x,y)

def plane_actionMean (x : ℝ) :=
  ∑ i, v i * ∫ y, (A.fibre v x).planeAction (φ i) x y ∂(A.fibre v x).law

theorem plane_work_slow (B : Bounds P D) (H : Target d) (x : ℝ) :
    P.Slow A.t (A.plane_priceWork φ v x) ∧ P.Slow A.t (A.plane_diagonalWork φ v x) ∧
    P.Slow A.t (A.plane_crossWork φ v x) := by
  obtain ⟨hb,he,hη,_,hr⟩ := B.basic_growth A.ht x
  have hw := (A.fibre v x).slow_variance B x
  have hs := (A.fibre v x).slow_sqrt B H x
  have hv : P.Slow A.t (fun y => (A.fibre v x).variance x y / 2) := by
    simp only [div_eq_mul_inv]
    exact hw.mul (Potential.Slow.const P A.ht _)
  exact ⟨hv.mul ((Potential.Slow.test P A.ht _ x).sub (Potential.Slow.test P A.ht _ x)),
    (hb.mul (A.plane_factorScore_slow φ v x)).add
      ((he.mul (A.plane_factorSlope_slow φ v x)).const_mul A.ht _),
    ((hr.mul hη).mul hs).mul (Potential.Slow.test P A.ht _ x)⟩

private theorem plane_combine (m : Fibre P) (x y : ℝ) :
    (∑ i, v i * m.planeAction (φ i) x y) =
      m.variance x y/2 *
        ((∑ i, v i * (φ i).dx.dx.φ (x,y)) - ∑ i, v i * (φ i).dx.φ (x,y)) +
      d.b (m.t,x,y) * (∑ i, v i * (φ i).dy.φ (x,y)) +
      d.eta (m.t,x,y)^2/2 * (∑ i, v i * (φ i).dy.dy.φ (x,y)) +
      d.rho (m.t,x,y) * d.eta (m.t,x,y) * sqrt (m.variance x y) *
        ∑ i, v i * (φ i).dx.dy.φ (x,y) := by
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold Fibre.planeAction; ring

theorem plane_action_work (x y : ℝ) :
    (∑ i, v i * (A.fibre v x).planeAction (φ i) x y) =
      A.scale * (A.plane_priceWork φ v x y + A.plane_diagonalWork φ v x y + A.plane_crossWork φ v x y) +
      A.L * P.spatialDrift A.t x y := by
  have hdx : testDx (plane_potentialTest φ v A.scale) =
      plane_potentialTest (fun i => (φ i).dx) v A.scale :=
    Subtype.ext (funext (plane_testDx_potential φ _ _))
  have hdy : testDy (plane_potentialTest φ v A.scale) =
      plane_potentialTest (fun i => (φ i).dy) v A.scale :=
    Subtype.ext (funext (plane_testDy_potential φ _ _))
  have he : (A.fibre v x).t = A.t := rfl
  rw [plane_combine φ v]
  simp only [he,plane_priceWork,plane_diagonalWork,plane_crossWork,plane_factorScore,plane_factorSlope,
    Potential.spatialDrift,hdx,hdy,plane_testDx_potential,plane_testDy_potential,plane_potentialTest_apply]
  have := A.scale_pos
  field_simp
  ring

theorem plane_action_split (B : Bounds P D) (H : Target d) (x : ℝ) :
    A.plane_actionMean φ v x = A.scale * (
        (∫ y, A.plane_priceWork φ v x y ∂(A.fibre v x).law) +
        (∫ y, A.plane_diagonalWork φ v x y ∂(A.fibre v x).law) +
        ∫ y, A.plane_crossWork φ v x y ∂(A.fibre v x).law) +
      A.L * ∫ y, P.spatialDrift A.t x y ∂(A.fibre v x).law := by
  let f := A.fibre v x
  have hi (i : ι) := ((f.plane_average (φ i) B H x).1).const_mul (v i)
  obtain ⟨hp,hd,hc⟩ := A.plane_work_slow φ v B H x
  have hj := f.integrable_slow ((hp.add hd).add hc)
  have hk := f.integrable_slow (Potential.drift_slow B A.ht x)
  unfold plane_actionMean
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_add (f.integrable_slow hp)
      (f.integrable_slow hd),← integral_add (f.integrable_slow (hp.add hd)) (f.integrable_slow hc),
    ← integral_const_mul,← integral_add (hj.const_mul _) (hk.const_mul _)]
  exact integral_congr_ae (ae_of_all _ (A.plane_action_work φ v x))

end Family
end
end LSV.Interval

/-! ## The conditional dissipation estimate -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D}

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d) (v : ι → ℝ)

def plane_fibreRate (x : ℝ) := A.plane_actionMean φ v x - (d.a (A.t,x)/2*A.spatial v x + A.timePart v x)

def plane_correctedRate (D : Directions d) (H : Target d) (x S : ℝ) :=
  A.plane_fibreRate φ v x - A.scale/2 * A.plane_priceCorrection φ v D H x S

theorem plane_corrected_identity (hφ : A.test = fun i => (φ i).bounded)
    {x : ℝ} (h : B.Good A.t x) (H : Target d) (S : ℝ) :
    A.plane_correctedRate φ v D H x S =
      2*A.t*(A.fibre v x).entropy +
      A.scale * (∫ y, A.plane_entropyLoss φ v D H x S y ∂(A.fibre v x).law) +
      A.L * ((∫ y, P.Ut (A.t,y) ∂(A.fibre v x).law) +
        ∫ y, P.spatialDrift A.t x y ∂(A.fibre v x).law) := by
  have hd : (∫ y, A.plane_diagonalWork φ v x y ∂(A.fibre v x).law) =
      (∫ y, A.plane_factorLoss φ v D x y ∂(A.fibre v x).law) := A.plane_diagonal_energy φ hφ v h
  have hm : (∫ y, A.plane_crossWork φ v x y ∂(A.fibre v x).law) =
      -(∫ y, A.plane_crossLoss φ v D x y ∂(A.fibre v x).law) :=
    A.plane_mixed_energy φ hφ v h H (A.plane_tiltedDx φ v x)
  rw [plane_correctedRate,plane_fibreRate,timePart,A.plane_action_split φ v B H,hd,hm,
    (A.plane_loss_integral φ v h H S).2]
  linarith only [A.plane_price_energy φ hφ v h H S]

end Family

theorem Bounds.plane_conditional_estimate (B : Bounds P D) (H : Target d) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → PlaneTest d),
      A.test = (fun i => (φ i).bounded) → A.scale = A.t^2 → ∀ (v : ι → ℝ) (x S : ℝ),
      B.Good A.t x → |H.ax (A.t,x)| ≤ H.K → B.OnSection A.t x (A.fibre v x).law →
      let f := A.fibre v x
      A.plane_correctedRate φ v D H x S +
        d.margin/2 * A.t^2 * (∫ y, A.plane_dissipation φ v x y ∂f.law) ≤
        C * (∫ y, d.source A.t x S f.law y ∂f.law) +
        (K-A.L) * (∫ y, P.R (A.t,y) ∂f.law) + A.L*P.C*f.cost := by
  obtain ⟨C,K,hC,hK,h⟩ := B.plane_entropy_dissipation H
  refine ⟨C,K,hC,hK,?_⟩
  intro ι _ A φ hφ ht v x S hg hx hl f
  rw [A.plane_corrected_identity φ v hφ hg H S,ht]
  have hd : (∫ y, P.Ut (A.t,y) ∂f.law) + (∫ y, P.spatialDrift A.t x y ∂f.law) +
      (∫ y, P.R (A.t,y) ∂f.law) ≤ P.C*f.cost := f.drift_bound B x
  have he := h ι A φ hφ v x S hg hx hl
  dsimp only [f] at *
  linarith only [he,mul_le_mul_of_nonneg_left hd A.L_pos.le]

end
end LSV.Interval
