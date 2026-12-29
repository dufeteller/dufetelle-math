/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRealizedMarket
import DufetelleMath.MathematicalFinance.CIRMovingForwardIntervals

/-! Common radii for the realized branches on all sufficiently short initial intervals. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

set_option backward.isDefEq.respectTransparency false
variable {ν rate T a₀ a₁ r B ξ b : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  {n : ℕ} {a ρ : Icc (0:ℝ) T → ℝ → ℝ}
  (h : CIRMovingMarketData (n+1) a ρ a₀ a₁ r)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "Θ" => Icc (0:ℝ) T
local notation "P₀" => (∀ t : Θ, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j:ℝ) t.val)
local notation "ι[" t "]" => cirMovingInitialInclusion t

variable (g : CIRMovingMarketData n a ρ a₀ a₁ r) (hw : CIRMovingMarketBounds a ρ b ν rate ξ B)

/-- One set of radii works on all shorter initial intervals for the
analytic solutions and their realized pricing laws. -/
def HasCIRMovingRealizedIntervals (hs : 2 ≤ n+1) (P : P₀) (τ : ℝ) : Prop :=
  ∃ M H R d K ε η : ℝ, 0 ≤ M ∧ 0 ≤ H ∧ 0 < R ∧ 0 < d ∧ 0 ≤ K ∧ 0 < ε ∧ 0 < η ∧
    IsCIRMovingTolerance hν hr a₀ a₁ r B ξ η ∧
    ∀ (t : Θ) (ht : 0 < t.val), t.val ≤ τ →
      HasCIRMovingRealizedMarket hν hr (h.surface t) ht (t.2.2.trans hT') hs
        (g.initial t) (hw.initial t) M (P t) H (cirMovingMarketAlgebraBudget t.val (n+1) K)
        R d ε η

theorem HasCIRMovingPositiveIntervals.realized (hT : 0 < T) (hb : 1 < b) (hξ : 0 < ξ)
    (hs : 2 ≤ n+1) (P : P₀) (he : IsCIRMovingJetFamily hν hr g.surface (g.drifts hw) hT' P)
    {τ : ℝ} (hi : HasCIRMovingPositiveIntervals hν hr h hT' hs b P τ) :
    HasCIRMovingRealizedIntervals hν hr h hT' g hw hs P τ := by
  obtain ⟨M,H,R,d,K,ε,η,hM,hH,hR,hd,hK,hε,hη,htol,hp⟩ := hi
  obtain ⟨N,_,hj⟩ := exists_cirMovingSourceJet (ν:=ν) (rate:=rate) (ξ:=ξ) (b:=b) hT.le h
  refine ⟨M,H,R,d,K,ε,η,hM,hH,hR,hd,hK,hε,hη,htol,?_⟩
  intro t ht ht'
  have hj' := HasCIRMovingSourceJet.initial hj t (volume.restrict (Ioc 0 t.val))
  exact HasCIRMovingPositiveMarket.realized hν hr (h.surface t) ht (t.2.2.trans hT') hs
    (g.initial t) (hw.initial t) hb hξ htol hj' (P t) (he t) (hp t ht ht')

end DufetelleMath.MathematicalFinance
