/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ActualEntropyNumeratorLimit
import LSV.StrongExistence.EntropySignedLimitIdentification
import LSV.StrongExistence.EntropyWeakCompactness

/-! The two signed weak cluster fields use a common filter refining the
already selected Fourier subsequence. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

noncomputable section

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

/-- The selected finite dissipation budget bounds both signed scores
in the same physical (L^2) rectangle. -/
theorem finiteEntropyFields_uniform_L2 (hg : g.SmoothFactorTimeProfile) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      ‖(S.finiteEntropyPriceField_memLp n).toLp (S.finiteEntropyPriceField n)‖ ≤ B ∧
        ‖(S.finiteEntropyFactorField_memLp n).toLp (S.finiteEntropyFactorField n)‖ ≤ B := by
  obtain ⟨G,hG,hbound⟩ := S.actual_dissipation_sum_budget hg
  refine ⟨Real.sqrt G,Real.sqrt_nonneg _,fun n => ?_⟩
  have he {f : ℝ × (ℝ × ℝ) → ℝ} (hf : MemLp f 2 μ) :
      ‖hf.toLp f‖^2 = ∫ w, (f w)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with w hw
    rw [hw,Real.inner_apply,pow_two]
  have hi := S.finiteEntropyField_square_integral n
  rw [integral_add (S.finiteEntropyPriceField_memLp n).integrable_sq
    (S.finiteEntropyFactorField_memLp n).integrable_sq] at hi
  rw [← he (S.finiteEntropyPriceField_memLp n),← he (S.finiteEntropyFactorField_memLp n)] at hi
  have hh := hi.le.trans (hbound n)
  have hgs := Real.sq_sqrt hG
  have hnX := norm_nonneg ((S.finiteEntropyPriceField_memLp n).toLp (S.finiteEntropyPriceField n))
  have hnY := norm_nonneg ((S.finiteEntropyFactorField_memLp n).toLp (S.finiteEntropyFactorField n))
  have hsX := sq_nonneg ‖(S.finiteEntropyPriceField_memLp n).toLp (S.finiteEntropyPriceField n)‖
  have hsY := sq_nonneg ‖(S.finiteEntropyFactorField_memLp n).toLp (S.finiteEntropyFactorField n)‖
  constructor
  · apply (sq_le_sq₀ hnX (Real.sqrt_nonneg _)).mp
    rw [hgs]
    linarith only [hh,hsY]
  · apply (sq_le_sq₀ hnY (Real.sqrt_nonneg _)).mp
    rw [hgs]
    linarith only [hh,hsX]

namespace DissipationRepresentative

variable {S} {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- Along any ultrafilter on the selected Fourier subsequence, both signed
fields have weak cluster fields. The latter agree with the canonical
signed derivative on the nonzero set of that same limiting density. -/
theorem actual_entropy_signed_weak_limit (hg : g.SmoothFactorTimeProfile)
    (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop) :
    ∃ U V : Lp ℝ 2 μ,
      (∀ h : Lp ℝ 2 μ, Tendsto (fun j => ⟪(S.finiteEntropyPriceField_memLp (L.index j)).toLp
        (S.finiteEntropyPriceField (L.index j)),h⟫_ℝ) l (𝓝 ⟪U,h⟫_ℝ)) ∧
      (∀ h : Lp ℝ 2 μ, Tendsto (fun j => ⟪(S.finiteEntropyFactorField_memLp (L.index j)).toLp
        (S.finiteEntropyFactorField (L.index j)),h⟫_ℝ) l (𝓝 ⟪V,h⟫_ℝ)) ∧
      ∀ᵐ w ∂μ, r.fullEntropyPriceField w = {z | L.density z ≠ 0}.indicator U w ∧
        r.fullEntropyFactorField w = {z | L.density z ≠ 0}.indicator V w := by
  obtain ⟨B,_,hB⟩ := S.finiteEntropyFields_uniform_L2 hg
  have bx := Eventually.of_forall (f := (l : Filter ℕ)) (fun j => (hB (L.index j)).1)
  have by' := Eventually.of_forall (f := (l : Filter ℕ)) (fun j => (hB (L.index j)).2)
  obtain ⟨U,hU⟩ := hilbert_weak_limit_ultrafilter _ l B bx
  obtain ⟨V,hV⟩ := hilbert_weak_limit_ultrafilter _ l B by'
  refine ⟨U,V,hU,hV,?_⟩
  obtain ⟨_,⟨hcx,hC,hCstrong⟩⟩ := S.actual_entropy_price_roots_L2 hg L
  obtain ⟨hcy,hH,hHstrong⟩ := S.actual_entropy_factor_weight_root_L2 hg L
  have hL := r.full_entropy_signed_fields hg
  have hx := entropy_signed_fields_agree_of_pairings g.T g.initial.Lx g.initial.Ly g.initial.hLx g.initial.hLy
    U r.fullEntropyPriceField _ (Lp.memLp U) hL.1 hC (by
      intro φ
      obtain ⟨K,_,hK⟩ := continuous_active_rect_bound g.T g.initial.Lx g.initial.Ly
        (φ : ℝ × (ℝ × ℝ) → ℝ) φ.property.1.continuous
      have hh := weak_strong_L2_mul_test_limit hl _ _ U _ (φ : ℝ × (ℝ × ℝ) → ℝ)
        (fun j => S.finiteEntropyPriceField_memLp (L.index j)) hcx (Lp.memLp U) hC
        (by simpa only [Lp.toLp_coeFn] using hU) hCstrong B K bx φ.property.1.continuous.aestronglyMeasurable hK
      exact tendsto_nhds_unique hh ((r.full_entropy_numerator_pairing_limit hg φ).1.mono_left hl))
  have hy := entropy_signed_fields_agree_of_pairings g.T g.initial.Lx g.initial.Ly g.initial.hLx g.initial.hLy
    V r.fullEntropyFactorField _ (Lp.memLp V) hL.2.1 hH (by
      intro φ
      obtain ⟨K,_,hK⟩ := continuous_active_rect_bound g.T g.initial.Lx g.initial.Ly
        (φ : ℝ × (ℝ × ℝ) → ℝ) φ.property.1.continuous
      have hh := weak_strong_L2_mul_test_limit hl _ _ V _ (φ : ℝ × (ℝ × ℝ) → ℝ)
        (fun j => S.finiteEntropyFactorField_memLp (L.index j)) hcy (Lp.memLp V) hH
        (by simpa only [Lp.toLp_coeFn] using hV) hHstrong B K by' φ.property.1.continuous.aestronglyMeasurable hK
      exact tendsto_nhds_unique hh ((r.full_entropy_numerator_pairing_limit hg φ).2.mono_left hl))
  filter_upwards [hx,hy,S.entropy_inverse_weights_zero_iff hg L,
    S.limitCenteredPriceInverseDensity_nonnegative hg L,(S.actual_factor_inverse_density_L1 hg L).2.1]
    with w hx hy hzero hcx hcy
  by_cases hz : L.density w = 0
  · simp [Set.indicator_of_notMem, hz,fullEntropyPriceField,fullEntropyFactorField,hzero.1.mpr hz,hzero.2.mpr hz]
  · have hnx := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hcx (Ne.symm (fun h => hz (hzero.1.mp h))))
    have hny := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hcy (Ne.symm (fun h => hz (hzero.2.mp h))))
    have hs : w ∈ {z | L.density z ≠ 0} := hz
    simpa only [Set.indicator_of_mem hs] using And.intro (hx hnx).symm (hy hny).symm

end DissipationRepresentative
end LSV.ClassicalSelectedFiniteDensitySequence
