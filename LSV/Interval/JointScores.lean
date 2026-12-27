/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ScorePowers
import LSV.Interval.DissipationRate

/-!
# Measurable joint scores on the physical cylinder

The ordinary price mean uses the unweighted fibre. There is only
one scalar score representative, independently of the exponent.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → InteriorTest d} {L : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ}

namespace Window
variable (W : Window P ι) (ψ : ι → InteriorTest d) (q : PriceDensity d.T Q)
  {θ : ℝ → ι → ℝ} (hc : Continuous θ)

def priceField (θ : ℝ → ι → ℝ) (z : Cylinder) :=
  (W.family z.1.1).jointScore ψ (θ z.1.1) z.1.2 (q.score z.1) z.2

def factorField (θ : ℝ → ι → ℝ) (z : Cylinder) :=
  (W.family z.1.1).factorScore ψ (θ z.1.1) z.1.2 z.2

include hc in
theorem priceField_measurable : Measurable (W.priceField ψ q θ) := by
  let g (z : Cylinder) := testDx
    (potentialTest ψ (θ z.1.1) (W.family z.1.1).scale) (z.1.2,z.2)
  have hg : Measurable g := by
    simp only [g,testDx_potential]
    exact W.test_measurable (fun i => (ψ i).dx) hc
  have hm : Measurable (fun w : ℝ × ℝ => (W.family w.1).firstMean ψ (θ w.1) w.2) := by
    simp only [Family.firstMean,Fibre.average]
    exact ((W.u_measurable hc).mul hg).stronglyMeasurable.integral_prod_right'.measurable
  exact (q.score_measurable.comp measurable_fst).add (hg.sub (hm.comp measurable_fst))

include hc in
theorem factorField_measurable : Measurable (W.factorField ψ θ) := by
  have hy : Measurable (fun z : Cylinder => testDy
      (potentialTest ψ (θ z.1.1) (W.family z.1.1).scale) (z.1.2,z.2)) := by
    simp only [testDy_potential]
    exact W.test_measurable (fun i => (ψ i).dy) hc
  have ht : Measurable (fun z : Cylinder => W.time z.1.1) :=
    W.time_continuous.measurable.comp (measurable_fst.comp measurable_fst)
  exact hy.sub ((measurable_const.div (ht.pow_const (2 : ℕ))).mul
    (P.my.comp (ht.prodMk measurable_snd)))

end Window

namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)

def X (n : ℕ) := (S.W n).priceField (prefixTests φ n) q (S.θ n)
def Y (n : ℕ) := (S.W n).factorField (prefixTests φ n) (S.θ n)

theorem measurable_X (n : ℕ) : Measurable (S.X q n) :=
  (S.W n).priceField_measurable _ q (S.continuous n)

theorem measurable_Y (n : ℕ) : Measurable (S.Y n) :=
  (S.W n).factorField_measurable _ (S.continuous n)

def momentField (r : ℝ) (n : ℕ) (z : Cylinder) :=
  |z.1.1 * S.X q n z|^r + |z.1.1 * S.Y n z|^r

def scoreDensity (r : ℝ) (n : ℕ) (z : Cylinder) :=
  S.density q n z * S.momentField q r n z

theorem momentField_measurable (r : ℝ) (n : ℕ) : Measurable (S.momentField q r n) :=
  (((measurable_fst.comp measurable_fst).mul (S.measurable_X q n)).norm.pow_const r).add
    (((measurable_fst.comp measurable_fst).mul (S.measurable_Y n)).norm.pow_const r)

theorem scoreDensity_measurable (r : ℝ) (n : ℕ) : Measurable (S.scoreDensity q r n) :=
  (S.measurable q n).mul (S.momentField_measurable q r n)

theorem momentField_nonneg (r : ℝ) (n : ℕ) (z : Cylinder) : 0 ≤ S.momentField q r n z :=
  add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

theorem scoreDensity_nonneg (r : ℝ) (n : ℕ) (z : Cylinder) : 0 ≤ S.scoreDensity q r n z :=
  mul_nonneg (S.nonnegative q _ _) (S.momentField_nonneg q r n z)

end Approximation
end
end LSV.Interval
