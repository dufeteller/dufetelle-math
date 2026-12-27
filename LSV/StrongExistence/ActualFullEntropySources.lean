/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ActualEntropyPriceSources

/-! The two unabsorbed sources of (15.35), with the original signs and
the original Fourier subsequence. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

def finiteEntropyPriceSource (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  -(g.sampledField (n+1) g.timeK w*Real.sqrt (S.density n w))-
    S.finiteEntropyCovarianceSource n w/2+S.finiteEntropyReciprocalSource n w/2

def limitEntropyPriceSource (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  -(g.timeK w*Real.sqrt (L.density w))-
    S.limitEntropyCovarianceSource L w/2+S.limitEntropyReciprocalSource L w/2

def finiteEntropyFactorSource (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  g.sampledField (n+1) (fun z => g.timeDriftRem (z.1,z.2.2)) w*Real.sqrt (S.density n w)

def limitEntropyFactorSource (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  g.timeDriftRem (w.1,w.2.2)*Real.sqrt (L.density w)

private theorem entropy_toLp_real_smul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (c : ℝ) (u : X → ℝ) (hu : MemLp u 2 ν) :
    (hu.const_smul c).toLp (c • u) = c • hu.toLp u := by
  apply Lp.ext
  filter_upwards [(hu.const_smul c).coeFn_toLp,Lp.coeFn_smul c (hu.toLp u),hu.coeFn_toLp] with w h₁ h₂ h₃
  rw [h₁,h₂]
  change c*u w = c*(hu.toLp u) w
  rw [h₃]

/-- The two sources in the solved-grid entropy production converge in
the strong (L^2) topology on the same physical cell. -/
theorem actual_full_entropy_sources_L2 (L : S.StrongDensityLimit) (hg : g.SmoothFactorTimeProfile) :
    (∃ (hn : ∀ j, MemLp (S.finiteEntropyPriceSource (L.index j)) 2 μ)
      (h : MemLp (S.limitEntropyPriceSource L) 2 μ),
      Tendsto (fun j => (hn j).toLp (S.finiteEntropyPriceSource (L.index j))) atTop
        (𝓝 (h.toLp (S.limitEntropyPriceSource L)))) ∧
    (∃ (hn : ∀ j, MemLp (S.finiteEntropyFactorSource (L.index j)) 2 μ)
      (h : MemLp (S.limitEntropyFactorSource L) 2 μ),
      Tendsto (fun j => (hn j).toLp (S.finiteEntropyFactorSource (L.index j))) atTop
        (𝓝 (h.toLp (S.limitEntropyFactorSource L)))) := by
  refine ⟨?_,?_⟩
  · obtain ⟨hk,hK,ks⟩ := S.actual_entropy_sampled_density_root_L2 L g.timeK
      (g.smooth_timeK hg).continuous
    obtain ⟨hc,hC,cs⟩ := S.actual_entropy_covariance_source_L2 L hg
    obtain ⟨hr,hR,rs⟩ := S.actual_entropy_reciprocal_source_L2 L hg
    let a j w := g.sampledField (L.index j+1) g.timeK w*Real.sqrt (S.density (L.index j) w)
    let A w := g.timeK w*Real.sqrt (L.density w)
    let b j := S.finiteEntropyCovarianceSource (L.index j)
    let B := S.limitEntropyCovarianceSource L
    let c j := S.finiteEntropyReciprocalSource (L.index j)
    let C := S.limitEntropyReciprocalSource L
    have hl := (ks.neg.sub (cs.const_smul (1/2:ℝ))).add (rs.const_smul (1/2:ℝ))
    have ht (j : ℕ) : S.finiteEntropyPriceSource (L.index j) = -a j-(1/2:ℝ) • b j+(1/2:ℝ) • c j := by
      funext w
      dsimp [a,b,c,finiteEntropyPriceSource,Pi.smul_apply,smul_eq_mul]
      ring
    have hT : S.limitEntropyPriceSource L = -A-(1/2:ℝ) • B+(1/2:ℝ) • C := by
      funext w
      dsimp [A,B,C,limitEntropyPriceSource,Pi.smul_apply,smul_eq_mul]
      ring
    let hn (j : ℕ) : MemLp (S.finiteEntropyPriceSource (L.index j)) 2 μ :=
      (ht j).symm ▸ ((hk j).neg.sub ((hc j).const_smul (1/2:ℝ))).add ((hr j).const_smul (1/2:ℝ))
    let hi : MemLp (S.limitEntropyPriceSource L) 2 μ :=
      hT.symm ▸ (hK.neg.sub (hC.const_smul (1/2:ℝ))).add (hR.const_smul (1/2:ℝ))
    refine ⟨hn,hi,?_⟩
    have he (j : ℕ) : (hn j).toLp (S.finiteEntropyPriceSource (L.index j)) =
        -(hk j).toLp (a j)-(1/2:ℝ) • (hc j).toLp (b j)+(1/2:ℝ) • (hr j).toLp (c j) := by
      rw [← entropy_toLp_real_smul,← entropy_toLp_real_smul,← MemLp.toLp_neg,
        ← MemLp.toLp_sub,← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (ae_of_all _ (congrFun (ht j)))
    have hE : hi.toLp (S.limitEntropyPriceSource L) =
        -(hK.toLp A)-(1/2:ℝ) • hC.toLp B+(1/2:ℝ) • hR.toLp C := by
      rw [← entropy_toLp_real_smul,← entropy_toLp_real_smul,← MemLp.toLp_neg,
        ← MemLp.toLp_sub,← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (ae_of_all _ (congrFun hT))
    simpa only [he,hE,a,A,b,B,c,C] using hl
  · let d := fun z : ℝ × (ℝ × ℝ) => g.timeDriftRem (z.1,z.2.2)
    have hd : Continuous d := (g.smooth_timeDriftRem hg).continuous.comp
      (continuous_fst.prodMk continuous_snd.snd)
    exact S.actual_entropy_sampled_density_root_L2 L d hd

end LSV.ClassicalSelectedFiniteDensitySequence
