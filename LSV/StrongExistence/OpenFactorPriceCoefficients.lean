/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.OpenFactorLocalization
import LSV.StrongExistence.FactorFirstPricePrefactor

/-! The local coefficient conditions in Proposition 15.4 give the
price bounds used in the open-domain realization theorem. -/

open MeasureTheory Set Filter
set_option autoImplicit false

namespace LSV

/-- Only the spatial increments in the price variable enter this
comparison. The exceptional set for the local variance is in time. -/
theorem factorFirstPricePrefactor_open_factor_bounds
    (T : ℝ) (I : Set ℝ) (a : ℝ × ℝ → ℝ) (rootV ρ : ℝ × (ℝ × ℝ) → ℝ)
    {amin amax ρstar : ℝ} (hamin : 0 < amin) (hρ₀ : 0 ≤ ρstar) (hρ₁ : ρstar < 1)
    (haBounds : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc amin amax)
    (hρBound : ∀ t ∈ Icc 0 T, ∀ x z, z ∈ I → |ρ (t,(x,z))| ≤ ρstar)
    (hI : IsOpen I)
    (haLip : ∃ La : ℝ, 0 ≤ La ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ x y, |a (t,x) - a (t,y)| ≤ La * |x-y|)
    (hFactor : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ univ ×ˢ I →
      ∃ V Lv Lr : ℝ, 0 ≤ V ∧ 0 ≤ Lv ∧ 0 ≤ Lr ∧
        ∀ t ∈ Icc 0 T, ∀ x y z, (x,z) ∈ K → (y,z) ∈ K →
          |rootV (t,(x,z))| ≤ V ∧
          |rootV (t,(x,z)) - rootV (t,(y,z))| ≤ Lv * |x-y| ∧
          |ρ (t,(x,z)) - ρ (t,(y,z))| ≤ Lr * |x-y|) :
    let P := fun w : ℝ × (ℝ × ℝ) =>
      factorFirstPricePrefactor w.2.1 (a (w.1,w.2.1)) (rootV w) (ρ w)
    ∀ R : ℝ, 0 < R →
      ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ factorDomainCompact I R,
            ‖P (t,(x,z))‖ ≤ C ∧ ‖P (t,(y,z))‖ ≤ C ∧
            ‖P (t,(x,z)) - P (t,(y,z))‖ ≤ L * |x-y| := by
  intro P R hR
  let K := Icc (-R) R ×ˢ factorDomainCompact I R
  obtain ⟨La,hLa,ha⟩ := haLip
  obtain ⟨V,Lv,Lr,hV,hLv,hLr,hb⟩ := hFactor K
    (isCompact_Icc.prod (factorDomainCompact_isCompact I R))
    (fun w hw => ⟨mem_univ w.1, factorDomainCompact_subset hI hR hw.2⟩)
  obtain ⟨C,L,hC,hL,hCompare⟩ := factorFirstPricePrefactor_bounds (R := R) (M := amax)
    hamin hV hLa hLv hLr hρ₀ hρ₁
  refine ⟨C,L,hC,hL,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, ha] with t ht hta
  intro x hx y hy z hz
  have hzI := factorDomainCompact_subset hI hR hz
  obtain ⟨hxV,hVR,hρR⟩ := hb t ht x y z ⟨hx,hz⟩ ⟨hy,hz⟩
  have hyV := (hb t ht y y z ⟨hy,hz⟩ ⟨hy,hz⟩).1
  exact hCompare hx hy (haBounds t ht x) (haBounds t ht y) hxV hyV
    (hρBound t ht x z hzI) (hρBound t ht y z hzI) (hta x y) hVR hρR

end LSV
