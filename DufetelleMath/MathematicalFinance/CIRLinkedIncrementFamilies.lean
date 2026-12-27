/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInitialLinkedIncrements
import DufetelleMath.MathematicalFinance.CIRForwardMarketBranches
import DufetelleMath.MathematicalFinance.CIRSharedLightTolerance

/-! Locally unique states and their identified scalar increments on both market families. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {a b ν rate ξ r T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀
local notation "Loc[" w "]" => ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) w)
local notation "finite[" h "," k "," w "]" => fun j : ℤ =>
  cirEnergyMeasure_locallyFinite (zero_lt_one.trans h) k (j : ℝ) w

/-- Both relative fields on the compensated branch can be kept within
any prescribed positive tolerance, over the entire initial horizon. -/
theorem cirCompensatedGaussian_linkedIncrements (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianLocalBaseCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ HasCIRInitialLinkedIncrements hν hr n (Nat.le_succ_of_le hn) a
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (cirIncrementJetTolerance δ)
      (cirGaussianCompensatedPriceDensityAt a b) ξ := by
  intro inst₀ inst₁
  obtain ⟨Q,C,_,_,hj⟩ := exists_cirGaussianPriceJets ha.le hb.le ν (n+1)
  have hi := cirCompensatedGaussian_higherPhysicalInverse ha hb hν hr hξ
    (ha₀.trans_le (cirCompensatedGaussianLocalBaseCap_le hb hν hr hξ)) T₀ n
  obtain ⟨κ,β,hκ,hβ,hrf⟩ := cirCompensatedGaussian_lightReference ha hb hν hr hξ ha₀ hT₀
  obtain ⟨δ,hδ,hle,hsmall⟩ := exists_cirLightTolerance_below hν hr ξ ((0 : ℤ) : ℝ) a Q C hκ hη
  let q := cirGaussianLogScoreJet ha.le hb.le hT₀.le
  let c := cirGaussianCovarianceJet ha.le hb.le hT₀.le ν
  have hsrc {T : ℝ} (ht : 0 ≤ T) : HasCIRReferenceSources hν hr ht n a q c Q C :=
    hasCIRReferenceSources_of_jets hν hr ht n hn a (hj hT₀.le _).1 (hj hT₀.le _).2
  have hs := Nat.le_succ_of_le hn
  have hsol := HasCIRHigherPhysicalInverse.compensatedSmallMarketBranches hν hr n hs a q c Q C
    _ hi (fun ht => hsrc ht) (cirIncrementJetTolerance δ) (cirIncrementJetTolerance_pos hδ)
  have hh := HasCIRSmallInitialMarketBranches.linkedIncrements hν hr n hs a q c Q C _
    false T₀ ξ (cirGaussianCompensatedPriceDensityAt a b) hT₀
    (fun t => hj hT₀.le (volume.restrict (Ioc 0 t.val))) hκ hβ (fun t => hrf t 0)
    hδ hsmall (fun t => isCIRProbabilityReference_gaussian hν hr hb.le (a*t.val).toNNReal)
    (fun t ht => cirCompensatedJetEquation_massBalance ha hb.le hν hr ξ ht ((0 : ℤ) : ℝ) Int.cast_zero)
    (fun t => isCIRRegularReference_gaussian hν hr t.val ha hb.le)
    (cirGaussianCovarianceJet_value_bounds ha.le hb.le hT₀.le ν)
    (fun t ht => cirCompensatedGaussian_movingReference t ht ((0 : ℤ) : ℝ) Int.cast_zero
      ha hb hν hr hξ ha₀ hT₀) hsol
  refine hh.elim fun u hu => ⟨δ,hδ,hle,?_⟩
  have hu₀ : T₀ ≤ u := (hu.2.2.1 rfl).symm.le
  refine hu.2.2.2.elim fun U h₁ => h₁.elim fun V h₂ => h₂.elim fun H h₃ => h₃.elim fun r h₄ =>
    h₄.elim fun d h₅ => h₅.elim fun ε he => ⟨U,V,H,r,d,ε,he.1,he.2.1,he.2.2.1,?_⟩
  exact fun t ht hle' => he.2.2.2 t ht (hle'.trans hu₀)

/-- With only pointwise continuity in time, the marked tolerance can
be chosen before shrinking the stationary duration. -/
theorem cirPointwiseStationary_linkedIncrements (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) {η : ℝ} (hη : 0 < η) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ δ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ 0 < δ ∧ δ ≤ η ∧ HasCIRInitialLinkedIncrements hν hr (s-1) (by omega) a
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ (cirIncrementJetTolerance δ)
      (fun _ => cirStationaryPriceDensity b) ξ := by
  intro inst₀ inst₁
  have hi := cirPointwiseStationary_higherPhysicalInverse ha hb hν hr hξ hr₀ hr₁ ρ ht hρb
    (ha₀.trans_le (cirPointwiseStationaryLocalBaseCap_le hb hν hr hξ hr₀ hr₁ ρ)) s hs hM hρ hρB
  obtain ⟨κ,β,hκ,hβ,hrf⟩ := cirPointwiseStationary_lightReference ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb ha₀ s hs hM hρ hρB
  have he : s-1+1 = s := by omega
  have hn : 2 ≤ s-1 := by omega
  let Q := cirStationaryPriceScoreJetBound b (s-1+1)
  let C := |ξ * Real.sqrt (a * rate / ν)| * M
  obtain ⟨δ,hδ,hle,hsmall⟩ := exists_cirLightTolerance_below hν hr ξ ((0 : ℤ) : ℝ) a Q C hκ hη
  obtain ⟨τ,hτ,ht₀,hsol⟩ := HasCIRHigherPhysicalInverse.stationarySmallMarketBranches hν hr
    hT₀ ρ a ξ hb.le ht (s-1) hn hM (by rw [he]; exact hρ) (by rw [he]; exact hρB) _ hi
    (cirIncrementJetTolerance δ) (cirIncrementJetTolerance_pos hδ)
  have hjet (t : I) :=
    isCIRBoundedPriceJet_pointwiseCovariance (volume.restrict (Ioc 0 t.val)) ν rate a ξ hT₀.le ρ ht
      (s-1+1) hM (by rw [he]; exact hρ) (by rw [he]; exact hρB)
  let P := cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ
  let p := fun _ : ℝ => cirStationaryPriceDensity b
  have hb₀ (t : I) (h : 0 < t.val) : HasCIRMassBalance (ν := ν) (rate := rate) h
      ((0 : ℤ) : ℝ) p (P t 0) := by
    let incl := initialIntervalTimeInclusion t.prop.2
    exact cirPointwiseStationaryJetEquation_massBalance ha hb.le hν hr ξ h ((0 : ℤ) : ℝ)
      Int.cast_zero (fun z => ρ (incl z)) (fun z => hρb (incl z))
      (fun x => (ht x).comp incl.continuous) s hs hM
      (fun k hk z => hρ k hk (incl z)) (fun k hk z => hρB k hk (incl z))
  have hh := HasCIRSmallInitialMarketBranches.linkedIncrements hν hr (s-1)
    (Nat.le_succ_of_le hn) a (cirStationaryPriceScoreJet b)
    (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ) Q C P true τ ξ p hτ
    (fun t => ⟨isCIRBoundedPriceJet_stationaryScore hb.le (s-1+1) _,hjet t⟩) hκ hβ
    (fun t => hrf t 0) hδ hsmall (fun _ => isCIRProbabilityReference_stationary hν hr hb.le)
    hb₀ (fun t => isCIRRegularReference_stationary hν hr t.val hb.le)
    (cirPointwiseCovarianceJet_value_bounds ν rate a ξ hT₀.le ρ ht s hM hρ hρB)
    (fun t h => cirPointwiseStationary_movingReference t h ((0 : ℤ) : ℝ) Int.cast_zero
      ha hb hν hr hξ hr₀ hr₁ hT₀ ρ ht hρb ha₀ s hs hM hρ hρB) hsol
  exact hh.elim fun u hu => ⟨u,δ,hu.1,hu.2.1.trans ht₀,hδ,hle,hu.2.2.2⟩

end DufetelleMath.MathematicalFinance
