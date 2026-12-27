/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.LimitOccupationMoments
import LSV.PositiveFactor.Scaffold.LogSobolevBridge
import LSV.PositiveFactor.Scaffold.PhysicalSobolevBridge
import LSV.PositiveFactor.Scaffold.PhysicalCommonLaw

/-! Assemble the exact book range on the same law as the SDE. This is a
conditional intermediate criterion: it must be instantiated from the
uniform moment/entropy bounds on the selected approximations. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston

/-- The book's global positive-time Sobolev conclusion, with actual weak
spatial fields for the zero extension to R². -/
def PositiveSobolevRegularity (T ν g : ℝ) (p : PositiveSpaceTime → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < T →
    let κ := volume.restrict (Icc δ T)
    (∃ Dx Dy : PositiveSpaceTime → ℝ,
      Integrable Dx (κ.prod volume) ∧ Integrable Dy (κ.prod volume) ∧
      ∀ᵐ t ∂κ, HasWeakDirectionalDerivative (fun z => p (t,z)) (fun z => Dx (t,z)) (1,0) ∧
        HasWeakDirectionalDerivative (fun z => p (t,z)) (fun z => Dy (t,z)) (0,1)) ∧
    (∀ r : ℝ, 1 < r → r < 2*ν/(ν+g) → ∃ Gx Gy : PositiveSpaceTime → ℝ,
      MemLp (fun w => (p w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume) ∧
      MemLp Gx (ENNReal.ofReal r) (κ.prod volume) ∧ MemLp Gy (ENNReal.ofReal r) (κ.prod volume) ∧
      ∀ᵐ t ∂κ, HasWeakDirectionalDerivative (fun z => (p (t,z))^(1/r)) (fun z => Gx (t,z)) (1,0) ∧
        HasWeakDirectionalDerivative (fun z => (p (t,z))^(1/r)) (fun z => Gy (t,z)) (0,1))

variable {T : ℝ} {hT : 0 < T}
  {Qn : ℕ → ProbabilityMeasure (PositivePath T)} {pn : ℕ → PositiveSpaceTime → ℝ}
  {μlog : ProbabilityMeasure (ℝ × ℝ)} {q : Icc (0 : ℝ) T → ProbabilityMeasure ℝ}

/-- For each exponent r in the exact range, the two factor moments and the
Jacobian moment follow from orders strictly above -ν in log coordinates. -/
theorem positive_physical_root_of_limit_energy
    (C : PositiveCommonLimit T hT Qn pn μlog q)
    (ν g c lam : ℝ) (hg : 1 ≤ g) (hν : g < ν) (hc : 0 < c) (hlam : 0 ≤ lam)
    (S : PositiveSpaceTime → ℝ) (hSm : Measurable S) (hS : ∀ w, 0 < S w)
    (hSl : ∀ᵐ w ∂positiveCylinder T, c/(1+Real.exp w.2.2)^lam ≤ S w)
    (hm : ∀ a : ℝ, -ν < a → Integrable (fun w => Real.exp (a*w.2.2)*C.density w) (positiveCylinder T))
    (δ : ℝ) (hδ : 0 < δ) (r : ℝ) (hr : 1 < r) (hrν : r < 2*ν/(ν+g))
    (D : FactorDerivative T δ C.density (fun w => C.density w/(S w^2/Real.exp w.2.2)))
    (X : PositiveSpaceTime → ℝ) (hXm : Measurable X)
    (hX : MemLp X (ENNReal.ofReal r) ((volume.restrict (Icc δ T)).prod volume))
    (hwX : ∀ᵐ t ∂volume.restrict (Icc δ T),
      HasWeakDirectionalDerivative (fun z => (C.density (t,z))^(1/r)) (fun z => X (t,z)) (1,0)) :
    let κ := volume.restrict (Icc δ T)
    let pY := physicalOccupationDensity C.density
    ∃ Gx Gy : PositiveSpaceTime → ℝ,
      MemLp (fun w => (pY w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume) ∧
      MemLp Gx (ENNReal.ofReal r) (κ.prod volume) ∧ MemLp Gy (ENNReal.ofReal r) (κ.prod volume) ∧
      ∀ᵐ t ∂κ, HasWeakDirectionalDerivative (fun z => (pY (t,z))^(1/r)) (fun z => Gx (t,z)) (1,0) ∧
        HasWeakDirectionalDerivative (fun z => (pY (t,z))^(1/r)) (fun z => Gy (t,z)) (0,1) := by
  intro κ pY
  obtain ⟨hr2,hrβ,hβg,hβν⟩ := root_exponents ν g r hg hν hr hrν
  let β := r/(2-r)
  have hβ : 0 < β := div_pos (by linarith) (sub_pos.mpr hr2)
  have hν0 : 0 < ν := by linarith
  have hsub : Icc δ T ⊆ Icc 0 T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hle : κ.prod volume ≤ positiveCylinder T :=
    Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hneg : -ν < -β := by dsimp [β]; linarith only [hβν]
  have hpos : -ν < (1+2*lam)*β := by nlinarith only [hν0,hβ,hlam,mul_nonneg hlam hβ.le]
  have hJ : -ν < -r := by linarith only [hrβ,hβν]
  obtain ⟨hMa,hMb⟩ := positive_target_weight_integrability κ C.density S C.measurable hSm C.nonnegative
    c lam β hc hlam hβ (hSl.filter_mono (ae_mono hle)) ((hm _ hneg).mono_measure hle)
    ((hm _ hpos).mono_measure hle)
  obtain ⟨hroot,hY,hYw,hwY⟩ := positive_weighted_log_factor_root T δ C.density S
    (C.integrable.mono_measure hle) C.nonnegative hS D r hr hr2 hMa hMb
  exact positive_physical_root_transport κ C.density X _ C.measurable C.nonnegative r hr hXm
    hroot hX hY hYw ((hm _ hJ).mono_measure hle) (hwX.and hwY)

/-- Regularity for the very same physical occupation density as lot E.
Inputs are intermediate energy fields, not part of the production theorem's
contract. The raw L1 gradient is deduced from a root strictly in range. -/
theorem positive_same_law_sobolev
    (C : PositiveCommonLimit T hT Qn pn μlog q)
    (ν γ ω c lam : ℝ) (hν : max 1 (γ+ω) < ν) (hc : 0 < c) (hlam : 0 ≤ lam)
    (S : PositiveSpaceTime → ℝ) (hSm : Measurable S) (hS : ∀ w, 0 < S w)
    (hSl : ∀ᵐ w ∂positiveCylinder T, c/(1+Real.exp w.2.2)^lam ≤ S w)
    (hm : ∀ a : ℝ, -ν < a → Integrable (fun w => Real.exp (a*w.2.2)*C.density w) (positiveCylinder T))
    (hD : ∀ δ : ℝ, 0 < δ → δ < T →
      Nonempty (FactorDerivative T δ C.density (fun w => C.density w/(S w^2/Real.exp w.2.2))))
    (hX : ∀ δ : ℝ, 0 < δ → δ < T → ∀ r : ℝ, 1 < r → r < 2*ν/(ν+max 1 (γ+ω)) →
      ∃ X : PositiveSpaceTime → ℝ, Measurable X ∧
        MemLp X (ENNReal.ofReal r) ((volume.restrict (Icc δ T)).prod volume) ∧
        ∀ᵐ t ∂volume.restrict (Icc δ T),
          HasWeakDirectionalDerivative (fun z => (C.density (t,z))^(1/r)) (fun z => X (t,z)) (1,0)) :
    PositiveSobolevRegularity T ν (max 1 (γ+ω)) (physicalOccupationDensity C.density) := by
  intro δ hδ hδT κ
  let g := max 1 (γ+ω)
  have hg : 1 ≤ g := le_max_left _ _
  have hν' : g < ν := hν
  have hden : 0 < ν+g := by linarith
  have hreg : 1 < 2*ν/(ν+g) := (lt_div_iff₀ hden).2 (by linarith)
  obtain ⟨D⟩ := hD δ hδ hδT
  let pY := physicalOccupationDensity C.density
  have hroot (r : ℝ) (hr : 1 < r) (hrν : r < 2*ν/(ν+g)) :
      ∃ Gx Gy : PositiveSpaceTime → ℝ,
        MemLp (fun w => (pY w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume) ∧
        MemLp Gx (ENNReal.ofReal r) (κ.prod volume) ∧ MemLp Gy (ENNReal.ofReal r) (κ.prod volume) ∧
        ∀ᵐ t ∂κ, HasWeakDirectionalDerivative (fun z => (pY (t,z))^(1/r)) (fun z => Gx (t,z)) (1,0) ∧
          HasWeakDirectionalDerivative (fun z => (pY (t,z))^(1/r)) (fun z => Gy (t,z)) (0,1) := by
    obtain ⟨X,hXm,hXlp,hwX⟩ := hX δ hδ hδT r hr hrν
    exact positive_physical_root_of_limit_energy C ν g c lam hg hν' hc hlam S hSm hS hSl hm δ hδ r hr hrν D X hXm hXlp hwX
  refine ⟨?_,hroot⟩
  let r := (1+2*ν/(ν+g))/2
  have hr : 1 < r := by dsimp [r]; linarith
  have hrν : r < 2*ν/(ν+g) := by dsimp [r]; linarith
  obtain ⟨X,Y,hp,hX',hY,hw⟩ := hroot r hr hrν
  have hsub : Icc δ T ⊆ Icc 0 T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hle : κ.prod volume ≤ positiveCylinder T :=
    Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hpY : Integrable pY (κ.prod volume) :=
    physicalOccupationDensity_integrable κ C.measurable C.nonnegative (C.integrable.mono_measure hle)
  obtain ⟨hx,hy,hfib,_⟩ := spaceTime_inverse_root_chain_coordinates κ pY X Y r hr hpY
    (ae_of_all _ (physicalOccupationDensity_nonnegative C.nonnegative)) hp hX' hY
    (hw.mono (fun _ ht => ht.1)) (hw.mono (fun _ ht => ht.2))
  exact ⟨_,_,hx,hy,hfib.mono (fun _ ht => ⟨ht.2.2.2.1,ht.2.2.2.2⟩)⟩

end
end LSV.PositiveFactor.Scaffold
