/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarLocalItoExpected
import LSV.StrongExistence.SpecifiedPositiveRealization

/-! Compact exhaustion for pathwise uniqueness of the scalar factor of
a selected weak solution. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval Topology
set_option autoImplicit false
set_option maxHeartbeats 5500000

namespace LSV.OriginalLSVCoefficientValues

/-- Scalar pathwise uniqueness on an open domain follows from bounds,
ellipticity and space Lipschitz continuity on an exhaustion by compact
intervals. Each set of good times is shared by all spatial points of
its interval. No condition on the support of the initial law inside a
fixed compact interval is needed. -/
theorem scalarFactorPathwiseUniqueIn_of_compact_bounds
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (c : FactorFirstCoefficients) (J : Set ℝ)
    (l r : ℕ → ℝ) (hlr : ∀ n, l n ≤ r n)
    (hcover : ∀ K : Set ℝ, IsCompact K → K ⊆ J → ∃ n, K ⊆ Ioo (l n) (r n))
    (hlocal : ∀ n, ∃ A B δ K : ℝ, 0 < δ ∧ δ ≤ A ∧ 0 ≤ B ∧ 0 ≤ K ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
        (∀ x ∈ Icc (l n) (r n),
          δ ≤ c.factorDiffusion (t,x) ∧ c.factorDiffusion (t,x) ≤ A ∧ |c.factorDrift (t,x)| ≤ B) ∧
        ∀ x ∈ Icc (l n) (r n), ∀ y ∈ Icc (l n) (r n),
          |c.factorDiffusion (t,x)-c.factorDiffusion (t,y)| ≤ K*|x-y|) :
    d.ScalarFactorPathwiseUniqueIn hT.le c J := by
  intro Ω _ μ _ ℱ hcomplete W hW hWc X Y M N hX hY hM hN hEX hEY hinit hJ
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  have hp (P : Ω → C(Icc (0 : ℝ) d.T,ℝ)) (hP : StronglyAdapted ℱ (fun t ξ => P ξ t)) :
      IsStronglyProgressive ℱ (fun t ξ => c.factorDiffusion (t.val,P ξ t)) := by
    have hProg := hP.isStronglyProgressive_of_continuous (fun ξ => (P ξ).continuous)
    intro t
    exact (c.factorDiffusion_measurable.comp
      ((measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
        (hProg t).measurable)).stronglyMeasurable
  have hStop (n : ℕ) :
      let tx := fun ξ => scalarIntervalExit hT.le (l n) (r n) (X ξ)
      let ty := fun ξ => scalarIntervalExit hT.le (l n) (r n) (Y ξ)
      ∀ᵐ ξ ∂μ, ∀ t, X ξ (min t (min (tx ξ) (ty ξ))) = Y ξ (min t (min (tx ξ) (ty ξ))) := by
    intro tx ty
    obtain ⟨A,B,δ,K,hδ,hδA,hB,hK,hg⟩ := hlocal n
    let P := fun t =>
      (∀ x ∈ Icc (l n) (r n),
        δ ≤ c.factorDiffusion (t,x) ∧ c.factorDiffusion (t,x) ≤ A ∧ |c.factorDrift (t,x)| ≤ B) ∧
      ∀ x ∈ Icc (l n) (r n), ∀ y ∈ Icc (l n) (r n),
        |c.factorDiffusion (t,x)-c.factorDiffusion (t,y)| ≤ K*|x-y|
    let ν := volume.restrict (Ioc 0 d.T)
    obtain ⟨bad,hbad,hbm,hbz⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
    let Good := badᶜ
    have hGood : MeasurableSet Good := hbm.compl
    have hFull : ∀ᵐ t ∂ν, t ∈ Good := measure_eq_zero_iff_ae_notMem.mp hbz
    have hP (t : ℝ) (ht : t ∈ Good) : P t := by
      by_contra hn
      exact ht (hbad hn)
    exact d.scalar_factor_ae_eq_until_interval_exit (hT := hT)
      μ ℱ hcomplete W hW hWc X Y M N hX hY c.factorDiffusion c.factorDrift
      c.factorDiffusion_measurable c.factorDrift_measurable (hp X hX) (hp Y hY) hM hN hEX hEY
      (l n) (r n) (hlr n) hinit A B (δ^2) K (hδ.le.trans hδA) hB (sq_pos_of_pos hδ) hK
      Good hGood hFull (pow_le_pow_left₀ hδ.le hδA 2)
      (fun t x ht hx => by
        obtain ⟨h₁,h₂,h₃⟩ := (hP t ht).1 x hx
        exact ⟨by rwa [abs_of_nonneg (hδ.le.trans h₁)],h₃⟩)
      (fun t ht x hx => pow_le_pow_left₀ hδ.le ((hP t ht).1 x (Ioo_subset_Icc_self hx)).1 2)
      (fun t ht x y hx hy => (hP t ht).2 x hx y hy)
  have hAll := (ae_all_iff (μ := μ)).mpr hStop
  filter_upwards [hAll,hJ] with ξ he hj
  have hs : IsCompact (range (X ξ) ∪ range (Y ξ)) :=
    (isCompact_range (X ξ).continuous).union (isCompact_range (Y ξ).continuous)
  have hsub : range (X ξ) ∪ range (Y ξ) ⊆ J :=
    union_subset (range_subset_iff.mpr (fun t => (hj t).1))
      (range_subset_iff.mpr (fun t => (hj t).2))
  obtain ⟨n,hn⟩ := hcover _ hs hsub
  have hx := scalarIntervalExit_eq_horizon hT.le (l n) (r n) (X ξ) (fun t => hn (Or.inl ⟨t,rfl⟩))
  have hy := scalarIntervalExit_eq_horizon hT.le (l n) (r n) (Y ξ) (fun t => hn (Or.inr ⟨t,rfl⟩))
  have hq := he n
  rw [hx,hy,min_self] at hq
  ext t
  simpa only [min_eq_left (show t ≤ (⟨d.T,hT.le,le_rfl⟩ : Icc (0 : ℝ) d.T) from t.2.2)] using hq t

end LSV.OriginalLSVCoefficientValues
