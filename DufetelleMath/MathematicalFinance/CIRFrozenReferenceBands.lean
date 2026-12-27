/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenBand
import DufetelleMath.MathematicalFinance.CIRStationaryBaseSlices
import DufetelleMath.MathematicalFinance.CIRCompensatedBaseSlices
import DufetelleMath.MathematicalFinance.CIRCovarianceValueBounds

/-! Frozen light reference fields for both physical branches. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {a b ν rate ξ r T₀ : ℝ}
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "BC" => BoundedContinuousFunction ℝ ℝ

private theorem score_bound_all_dates {q : ℕ → ℝ → ℝ → ℝ} {n : ℕ} {Q : ℝ}
    (h : ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ q n Q) (t x : ℝ) : |q 0 t x| ≤ Q := by
  have hb := (h (Measure.dirac t)).bound
  rw [ae_dirac_eq,Filter.eventually_pure] at hb
  exact hb 0 (Nat.zero_le _) x

private theorem measurable_on_price_interval {c : ℕ → ℝ → ℝ → ℝ}
    (h : Measurable (fun v : ℝ × ℝ => c 0 v.1 v.2)) :
    Measurable (fun v : Θ × ℝ => c 0 v.1.val v.2) :=
  h.comp (measurable_fst.subtype_val.prodMk measurable_snd)

/-- Compensated reference. The reaction is the original time score.
The constants work on all bands, horizons and selections of dates. -/
theorem cirCompensatedGaussian_frozenBands (ha : 0 < a) (hb : 1 < b) (hν : 1 < ν)
    (hr : 0 < rate) (hξ : 0 < ξ) (hT₀ : 0 ≤ T₀)
    (ha₀ : a < cirCompensatedGaussianLocalBaseCap hb hν hr hξ) :
    let q := cirGaussianLogScoreJet ha.le hb.le hT₀
    let c := cirGaussianCovarianceJet ha.le hb.le hT₀ ν
    let R : C(Θ,BC) := cirGaussianCompensatedReactionPath ha.le hb.le
    ∃ Q C κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧
      ∀ j : ℝ, ∀ [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)],
      HasCIRFrozenBand hν hr ξ j a (fun t : Θ => q 0 t.val) (fun t => c 0 t.val)
        (fun t x => R t x) Q C ‖R‖ κ β := by
  intro q c R
  obtain ⟨κ,β,hκ,hβ,h⟩ := cirCompensatedGaussian_localBaseGarding_slices ha hb hν hr hξ ha₀ hT₀
  obtain ⟨Q,_,_,_,hq⟩ := exists_cirGaussianPriceJets ha.le hb.le ν 0
  obtain ⟨hm,C,_,hc⟩ := cirGaussianCovarianceJet_value_bounds ha.le hb.le hT₀ ν
  refine ⟨Q,C,κ,β,hκ,hβ,?_⟩
  intro j inst
  let G : C(Θ,BC) := cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
    (cirGaussianCompensatedCorrelationPath ha.le hb.le ν ξ (ν/rate))
  refine hasCIRFrozenBand_of_profiles hν hr ξ j a _ _ (cirGaussianCompensatedDriftPath ha.le hb.le)
    (cirGaussianCompensatedOperatorPriceScorePath ha.le hb.le j) R G hκ hβ ?_
    (fun t => hc t.val) (measurable_on_price_interval (c := c) hm) ?_
  · exact fun t => score_bound_all_dates (q := q) (n := 0) (fun τ => (hq hT₀ τ).1) t.val
  intro t
  have he := h ⟨T₀,hT₀,le_rfl⟩ t j
  exact ⟨he.1,he.2.2⟩

/-- Stationary case with pointwise time continuity of the correlation.
No continuity into the supremum norm is used. -/
theorem cirPointwiseStationary_frozenBands (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 ≤ T₀) (ρ : Θ → ℝ → ℝ) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ht : ∀ x, Continuous (fun t => ρ t x))
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let q := cirStationaryPriceScoreJet b
    let c := cirPointwiseCovarianceJet ν rate a ξ hT₀ ρ
    ∃ Q C κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧
      ∀ j : ℝ, ∀ [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)],
      HasCIRFrozenBand hν hr ξ j a (fun t : Θ => q 0 t.val) (fun t => c 0 t.val)
        (fun _ _ => 0) Q C 0 κ β := by
  intro q c
  obtain ⟨κ,β,hκ,hβ,h⟩ := cirPointwiseStationary_baseSlices ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ hρb ha₀ s hρ hρB
  obtain ⟨hm,C,_,hc⟩ := cirPointwiseCovarianceJet_value_bounds ν rate a ξ hT₀ ρ ht s hM hρ hρB
  refine ⟨cirStationaryPriceScoreJetBound b 0,C,κ,β,hκ,hβ,?_⟩
  intro j inst
  let G := cirLocalBaseCovarianceSlice ρ ν rate a ξ hρb (cirPointwiseStationary_contDiff_one ρ s hρ)
  have hg := hasCIRFrozenBand_of_profiles hν hr ξ j a (fun t : Θ => q 0 t.val)
    (fun t => c 0 t.val) (cirStationaryBoundedPriceDriftPath ha.le (zero_le_one.trans hb.le))
    (cirStationaryOperatorPriceScorePath (zero_le_one.trans hb.le) j) 0 G hκ hβ
    (fun t => score_bound_all_dates (isCIRBoundedPriceJet_stationaryScore hb.le 0) t.val)
    (fun t => hc t.val) (measurable_on_price_interval (c := c) hm)
  have he (t : Θ) := h ⟨T₀,hT₀,le_rfl⟩ t j
  have hx := hg (fun t => ⟨(he t).1,(he t).2.2⟩)
  have hn : ‖(0 : C(Θ,BC))‖ = 0 := @norm_zero C(Θ,BC) _
  rw [hn] at hx
  exact hx

end DufetelleMath.MathematicalFinance
