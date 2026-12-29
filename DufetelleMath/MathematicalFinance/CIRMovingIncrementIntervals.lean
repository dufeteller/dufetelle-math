/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingIncrementMarket
import DufetelleMath.MathematicalFinance.CIRMovingPositiveIntervals

/-! Simultaneous analytic selection of the calibrated increments on all short intervals. -/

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

/-- A common radius in the additive market norm controls the state and
the analytic increment pair on every sufficiently short initial segment.
The realized law and the analytic fields use identical observations. -/
def HasCIRMovingIncrementIntervals (hs : 2 ≤ n+1) (P : P₀) (τ : ℝ) : Prop :=
  ∃ M H R d K ε η : ℝ, 0 ≤ M ∧ 0 ≤ H ∧ 0 < R ∧ 0 < d ∧ 0 ≤ K ∧ 0 < ε ∧ 0 < η ∧
    IsCIRMovingTolerance hν hr a₀ a₁ r B ξ η ∧
    ∀ (t : Θ) (ht : 0 < t.val), t.val ≤ τ →
      HasCIRMovingRealizedMarket hν hr (h.surface t) ht (t.2.2.trans hT') hs
        (g.initial t) (hw.initial t) M (P t) H (cirMovingMarketAlgebraBudget t.val (n+1) K)
        R d ε η ∧
      HasCIRMovingIncrementMarket hν hr (h.surface t) ht (t.2.2.trans hT') hs
        (g.initial t) (hw.initial t) (P t) ε η

theorem HasCIRHigherPhysicalInverse.movingIncrements (hT : 0 < T) (hξ : 0 < ξ)
    (g : CIRMovingMarketData n a ρ a₀ a₁ r) (hb : CIRMovingMarketBounds a ρ b ν rate ξ B)
    (hb' : 1 < b) (hn : 2 ≤ n) (P : P₀) (he : IsCIRMovingJetFamily hν hr g.surface (g.drifts hb) hT' P)
    (hf : HasCIRUniformPricePath (n+2) a) (hi : HasCIRHigherPhysicalInverse hν hr T n P) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧
      HasCIRMovingIncrementIntervals hν hr h hT' g hb (Nat.le_succ_of_le hn) P τ := by
  have hs : 2 ≤ n+1 := Nat.le_succ_of_le hn
  obtain ⟨H,hH,hsol⟩ := HasCIRHigherPhysicalInverse.stateSolutionMaps hν hr T n P hi
  obtain ⟨M,hM,hj⟩ := exists_cirMovingSourceJet (ν:=ν) (rate:=rate) (ξ:=ξ) (b:=b) hT.le h
  obtain ⟨η,hη,htol⟩ := exists_cirMovingTolerance hν hr a₁ B h.positive h.gap hξ
  have hrad₀ := BanachLSV.cirIncrementRadius_pos (cirRescaledMomentBudget ν n)
    (cirIncrementJetTolerance_pos hη)
  obtain ⟨R,d,γ,τ,hrad,hr',hτ,hle,hsmall⟩ := exists_cirMovingBranchWindow hν hr n M hH hrad₀ hT
  obtain ⟨K,hK,hm⟩ := exists_cirMovingUniformEmbedding hs hf h.positive (fun t x => (h.bounds t x).1)
  obtain ⟨ε,hε,hd⟩ := exists_cirMovingAdditiveRadius (T₀:=T) (n+1) hK hrad.1.market_pos
  refine ⟨τ,hτ,hle,M,H,R,d,K,ε,η,hM,hH,hrad.1.state_pos,hrad.1.market_pos,hK,hε,hη,htol,?_⟩
  intro t ht ht'
  let i : C(Icc (0:ℝ) t.val,Θ) := ⟨ι[t],continuous_subtype_val.subtype_mk _⟩
  have hj' := HasCIRMovingSourceJet.initial hj t (volume.restrict (Ioc 0 t.val))
  have hrb := cirMovingMarketBranch hν hr (h.surface t) ht (t.2.2.trans hT') hn hs hj'
    (P t) hH hrad (hsol t ht.le) (hsmall t.val ht')
  have ha := HasCIRMovingMarketBranch.additive hν hr (h.surface t) ht (t.2.2.trans hT') hs
    (P t) hε (hd t.val t.2.2) (hm ht.le i) hrb
  have hp := HasCIRMovingAdditiveMarket.positive hν hr (h.surface t) ht (t.2.2.trans hT') hs
    (g.initial t) (hb.initial t) (P t) (he t) hξ (hd t.val t.2.2) hη htol hj' hrad hr' ha
  have hrm := HasCIRMovingPositiveMarket.realized hν hr (h.surface t) ht (t.2.2.trans hT') hs
    (g.initial t) (hb.initial t) hb' hξ htol hj' (P t) (he t) hp
  exact ⟨hrm,HasCIRMovingRealizedMarket.increments hν hr (h.surface t) ht (t.2.2.trans hT') hs
    (g.initial t) (hb.initial t) hj' (P t) hH hη (hd t.val t.2.2) hrad hr'
    (hsmall t.val ht') hrm⟩

end DufetelleMath.MathematicalFinance
