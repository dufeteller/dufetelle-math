/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakHilbertPricePrimitive
import Foundations.Analysis.LocallyIntegrableWeightedPrice

/-! Transport of all common weak price derivatives under a bounded change of fibre. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ E] in
/-- A weighted square-integrable vector section is locally integrable in Lebesgue measure. -/
theorem locallyIntegrable_priceSection {w : ℝ → ℝ} (hw : Continuous w)
    (hp : ∀ x, 0 < w x) (f : Lp E 2 (volume.withDensity (ENNReal.ofReal ∘ w))) :
    LocallyIntegrable f volume := by
  have h : LocallyIntegrable (fun x => ‖f x‖) volume :=
    locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp f).norm
  have hAC : volume ≪ volume.withDensity (ENNReal.ofReal ∘ w) :=
    withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  exact h.mono_enorm ((Lp.aestronglyMeasurable f).mono_ac hAC)
    (ae_of_all _ fun x => by rw [Real.enorm_of_nonneg (norm_nonneg (f x)),ofReal_norm])

variable [CompleteSpace E] [SeparableSpace E] [CompleteSpace F] [SeparableSpace F]

private theorem exists_continuousPriceSection (f g : ℝ → E)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hw : ∀ (a : E) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,g x⟫_ℝ*φ x) = -(∫ x, ⟪a,f x⟫_ℝ*deriv φ x)) :
    ∃ r : ℝ → E, f =ᵐ[volume] r ∧ Continuous r ∧ ∀ᵐ x ∂volume, HasDerivAt r (g x) x := by
  obtain ⟨r,er,hr,hd,_⟩ := exists_weakHilbert_unitIntervalBound f g hf hg hw
  refine ⟨r,er,?_,hd⟩
  rw [continuous_iff_continuousAt]
  intro x
  have hI : Icc (x-1) (x+1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have he := (hr (x-1) (x+1)).continuousOn
  rw [uIcc_of_le (by linarith)] at he
  exact he.continuousAt hI

/-- Equality of order zero under the observation L propagates to all common
weak derivatives. Only almost-everywhere representatives enter the hypotheses. -/
theorem weakPriceJet_map_ae (L : E →L[ℝ] F) {n : ℕ} (u : ℕ → ℝ → E) (v : ℕ → ℝ → F)
    (hu : ∀ d ≤ n, LocallyIntegrable (u d) volume)
    (hv : ∀ d ≤ n, LocallyIntegrable (v d) volume)
    (hU : ∀ d < n, ∀ (a : E) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,u (d+1) x⟫_ℝ*φ x) = -(∫ x, ⟪a,u d x⟫_ℝ*deriv φ x))
    (hV : ∀ d < n, ∀ (a : F) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,v (d+1) x⟫_ℝ*φ x) = -(∫ x, ⟪a,v d x⟫_ℝ*deriv φ x))
    (h : (L ∘ u 0) =ᵐ[volume] v 0) :
    ∀ d ≤ n, (L ∘ u d) =ᵐ[volume] v d := by
  intro d hd
  induction d with
  | zero => exact h
  | succ d ih =>
    have hd' := (Nat.le_succ d).trans hd
    obtain ⟨r,er,cr,dr⟩ := exists_continuousPriceSection _ _ (hu d hd') (hu _ hd) (hU d hd)
    obtain ⟨q,eq,cq,dq⟩ := exists_continuousPriceSection _ _ (hv d hd') (hv _ hd) (hV d hd)
    have hrq : L ∘ r = q := ((L.continuous.comp cr).ae_eq_iff_eq volume cq).mp
      (((er.fun_comp L).symm.trans (ih hd')).trans eq)
    filter_upwards [dr,dq] with x hx hy
    have e := L.hasFDerivAt.comp_hasDerivAt x hx
    rw [hrq] at e
    exact e.unique hy

end DufetelleMath.Analysis
