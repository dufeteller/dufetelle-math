/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootEnergy

/-!
# Removing the time power on the positive strips of (1.4)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


open LSV.Interval (Cylinder Model)

def StripEnergy (D : Market) (P : Parameters) (q : ℝ × ℝ → ℝ)
    (p : Cylinder → ℝ) (m : Mode) : Prop :=
  ∀ i : Axis, ∃ G : Cylinder → ℝ, i.Weak D P (i.root P q p) G ∧
    ∀ δ > (0:ℝ), IntegrableOn (fun z => q z.1*(4*i.cost P m z.2)*G z^2)
      {z : Cylinder | δ ≤ z.1.1} (D.model P).cylinder


theorem Axis.strip {D : Market} {P : Parameters} {q : ℝ × ℝ → ℝ}
    {a : ℕ} {m : Mode} {i : Axis} {G : Cylinder → ℝ}
    (hi : Integrable (fun z => i.weight P q a m z*G z^2) (D.model P).cylinder)
    (δ : ℝ) (hδ : 0 < δ) :
    IntegrableOn (fun z => q z.1*(4*i.cost P m z.2)*G z^2)
      {z : Cylinder | δ ≤ z.1.1} (D.model P).cylinder := by
  let f (z : Cylinder) := z.1.1^a
  let J := {z : Cylinder | δ ≤ z.1.1}
  have hh : MeasurableSet J := (measurable_fst.comp measurable_fst) measurableSet_Ici
  have hm : Measurable f := (measurable_fst.comp measurable_fst).pow_const _
  have hb : ∀ᵐ z ∂(D.model P).cylinder.restrict J, ‖(f z)⁻¹‖ ≤ (δ^a)⁻¹ := by
    filter_upwards [ae_restrict_mem hh] with z hz
    have hl := pow_le_pow_left₀ hδ.le (show δ ≤ z.1.1 from hz) a
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ((pow_pos hδ _).le.trans hl))]
    exact inv_anti₀ (pow_pos hδ _) hl
  have hj := (hi.integrableOn (s := J)).bdd_mul hm.inv.aestronglyMeasurable hb
  refine hj.congr ?_
  filter_upwards [ae_restrict_mem hh] with z hz
  have hp := pow_pos (hδ.trans_le (show δ ≤ z.1.1 from hz)) a
  dsimp only [Axis.weight,Pi.inv_apply,f]
  field_simp
theorem RootEnergy.strip {D : Market} {P : Parameters} {q : ℝ × ℝ → ℝ}
    {p : Cylinder → ℝ} {a : ℕ} {m : Mode} {K : ℝ}
    (h : RootEnergy D P q p a m K) : StripEnergy D P q p m := by
  intro i
  obtain ⟨G,hw,hi,_⟩ := h i
  exact ⟨G,hw,Axis.strip hi⟩

end
end LSV.Calibration.CIR
