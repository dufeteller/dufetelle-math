/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeightedHorizon

/-!
# The full uniform estimate (5.3) under the moment condition of Theorem 1
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

/-- The same price coupling, potential and upper bound work at all ranks,
for every positive penalty. The drain includes the mass term one.
The factor may start from zero and the correlation need only be Borel. -/
theorem weighted_uniform (D : Market) (P : Parameters)
    {μ : ProbabilityMeasure (ℝ × ℝ)} {b : ℝ} (hb : 1 + 1/min P.ν 1 < b)
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun w => w.2^b) (μ : Measure (ℝ × ℝ))) :
    ∃ (Z : V5.Coupling (D.data P) μ (V5.PriceSpace (D.data P)))
      (α : ℝ) (hα : 0 < α) (ha : α < min P.ν 1) (hb' : 2 < b) (K : ℝ),
      let U := Potential.weighted hα (lt_min_iff.mp ha).2 hb'.le
      let B := Weighted.barrier P hα ha hb'.le
      V5.PriceEquation D.a D.T Z.Q ∧ U.Initial μ ∧ 1+1/α < b ∧ 0 < K ∧
      ∀ (ι : Type) [Fintype ι] (φ : ι → smoothCompactTests)
        (ε : ℝ) (hε : 0 < ε),
        let A : Stage ι := ⟨P,U,φ⟩
        let J : Scheme ι _ μ := ⟨A,D,2,by decide,ε,hε,Z⟩
        ∃ u : ℝ → ι → ℝ, Continuous u ∧ u 0 = A.initial μ ∧ J.Solves u D.T ∧
          IntegrableOn (J.weightedDrain u B α b) (Ioc 0 D.T) ∧
          ∀ t : D.Time, J.stock u t + (∫ s in Ioc 0 D.T, J.weightedDrain u B α b s) ≤ K := by
  obtain ⟨α,j,hα,ha,hb',hμ,_,hαb,hj,_,hg,C,c,hc,hv⟩ := weighted_potential P hb hy hi
  obtain ⟨Z,hQ⟩ := (D.target P).coupling μ
  obtain ⟨q⟩ := LSV.Interval.priceDensity_of_kernel
    ((D.target P).elliptic.kernel D.pos.le) ((D.target P).gaussian hQ)
  let U := Potential.weighted hα (lt_min_iff.mp ha).2 hb'.le
  let B := Weighted.barrier P hα ha hb'.le
  let δ := min c (D.coercivity P)/2
  have hd : 0 < δ := half_pos (lt_min hc (D.coercivity_pos P))
  have hd₁ : 2*δ ≤ c := by unfold δ; linarith [min_le_left c (D.coercivity P)]
  have hd₂ : 2*δ ≤ D.coercivity P := by unfold δ; linarith [min_le_right c (D.coercivity P)]
  have hν := (lt_min_iff.mp ha).1
  obtain ⟨L,_,hL,hf⟩ := Score.weighted_source (D.target P) q hQ P hα hν
    (by linarith : 1 < b) (HolderConjugate.conjExponent hj) hg (mul_pos hd D.H.positive)
  let F := Score.forcing q (2*conjExponent j) L
  let r (s : ℝ) := C+c+D.mixedCost P + F s/(4*D.H.lo)
  let K := D.ceiling P U μ 2 (D.growthCost P α δ) (δ/2) r
  refine ⟨Z,α,hα,ha,hb',|K|+1,hQ,hμ,hαb,by positivity,?_⟩
  intro ι _ φ ε hε A J
  obtain ⟨u,hu,h₀,hs⟩ := J.global_evolution
  have h := J.weighted_horizon u B q hQ hu hs h₀ hμ rfl (Weighted.polynomial P hα ha hb'.le)
    rfl hα hν (by linarith : 0 < b) hd hd₁ hd₂ hv (F := F) hL (by
      filter_upwards [hf] with s hst
      intro ht
      exact hst ι φ U rfl (D.temp 2 ⟨s,ht⟩) (J.dualPath u ⟨s,ht⟩))
  exact ⟨u,hu,h₀,hs,h.1,fun t => (h.2 t).trans
    ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))⟩


end
end LSV.Calibration.CIR
