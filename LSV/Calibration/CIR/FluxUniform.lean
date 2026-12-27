/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxHorizon

/-!
# Uniform estimate (6.7) under the flux criterion (6.3) with only a first moment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

/-- The dyadic bounds for the actual scalar price density of the initial law. -/
def Flux.Criterion (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) (m : ℕ) :=
  ∃ q : LSV.Interval.PriceDensity D.T ((D.target P).prices μ),
    Nonempty (Flux.Approximation D.T ((D.target P).prices μ) (Score.J (D.data P) q) m)

/-- For each integer power at least two the constant is common to all
positive penalties and all finite families of tests. Both the coupling
and the superlinear potential are fixed before the choice of power. -/
theorem flux_uniform (D : Market) (P : Parameters) {K : ℝ≥0} (hr : D.Spatial K)
    {μ : ProbabilityMeasure (ℝ × ℝ)}
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    {m : ℕ} (hm : 2 ≤ m) (hg : Flux.Criterion D P μ m) :
    ∃ (Z : V5.Coupling (D.data P) μ (V5.PriceSpace (D.data P))) (S : Plain.Scales),
      Z.Q = (D.target P).prices μ ∧ V5.PriceEquation D.a D.T Z.Q ∧
      S.potential.Initial μ ∧ Tendsto (fun y => S.U y/y) atTop atTop ∧
      ∃ L : ℝ, 0 < L ∧
      ∀ (ι : Type) [Fintype ι] (φ : ι → smoothCompactTests)
        (ε : ℝ) (hε : 0 < ε),
        let A : Stage ι := ⟨P,S.potential,φ⟩
        let J : Scheme ι _ μ := ⟨A,D,m,by omega,ε,hε,Z⟩
        ∃ u : ℝ → ι → ℝ, Continuous u ∧ u 0 = A.initial μ ∧ J.Solves u D.T ∧
          IntegrableOn (J.plainDrain u (S.barrier P)) (Ioc 0 D.T) ∧
          ∀ t : D.Time, J.stock u t + (∫ s in Ioc 0 D.T, J.plainDrain u (S.barrier P) s) ≤ L := by
  obtain ⟨q,⟨G⟩⟩ := hg
  obtain ⟨S,hμ,_,_,ht,_,_,hg⟩ := plain_potential hy hi
  obtain ⟨C,hC⟩ := hg P
  let Z := Classical.choose ((D.target P).coupling μ)
  have hQ : V5.PriceEquation D.a D.T Z.Q := Classical.choose_spec ((D.target P).coupling μ)
  refine ⟨Z,S,rfl,hQ,hμ,ht,?_⟩
  let δ := D.coercivity P/4
  have hd : 0 < δ := div_pos (D.coercivity_pos P) (by norm_num)
  have hc : 4*δ ≤ D.coercivity P := by unfold δ; linarith
  obtain ⟨α,hα,ha⟩ := exists_between (lt_min P.positive (by norm_num : (0:ℝ) < 1/2))
  let k := D.fluxFactor P m α δ
  let r := D.fluxSource P q (G.remainder P δ) K m C α δ
  let L := D.ceiling P S.potential μ m k δ r
  refine ⟨|L|+1,by positivity,?_⟩
  intro ι _ φ ε hε A J
  obtain ⟨u,hu,h₀,hs⟩ := J.global_evolution
  have h := J.flux_horizon u (S.barrier P) q hQ hu hs h₀ hμ (S.polynomial P)
    rfl hr hd hc hm hα ha (C := C) (fun y hy => hC y hy.le) G
  exact ⟨u,hu,h₀,hs,h.1,fun t => (h.2 t).trans
    ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))⟩


end
end LSV.Calibration.CIR
