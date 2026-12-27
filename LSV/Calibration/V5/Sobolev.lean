/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.RootGradients

/-!
# The subcritical Sobolev estimates on the whole plane, including the boundary
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}
variable {p : Cylinder → ℝ} {pn : ℕ → Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {r δ : ℝ} {σ : ℕ → ℕ} {u : ℕ → Cylinder → ℝ} {v : ℝ × ℝ}
open LSV.Interval (DirectionalRegularity mixed_derivative Sobolev)

theorem DensityLimit.strong_late (h : DensityLimit P pn p) (hδ : 0 < δ) :
    Integrable (d.scalarModel.extended p) (d.scalarModel.slab δ) ∧
    (∀ n, Integrable (d.scalarModel.extended (pn n)) (d.scalarModel.slab δ)) ∧
    Tendsto (fun n => ∫ z, |d.scalarModel.extended (pn n) z - d.scalarModel.extended p z| ∂d.scalarModel.slab δ)
      atTop (𝓝 0) := by
  have hp := d.scalarModel.extended_integrable h.strong.1
  have hn (n : ℕ) := d.scalarModel.extended_integrable (h.strong.2.1 n)
  have hl := d.scalarModel.slab_le hδ.le
  refine ⟨hp.mono_measure hl,fun n => (hn n).mono_measure hl,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.strong.2.2
    (fun _ => integral_nonneg fun _ => abs_nonneg _)
  intro n
  exact (integral_mono_measure hl (ae_of_all _ fun _ => abs_nonneg _)
    ((hn n).sub hp).abs).trans_eq (d.scalarModel.extended_distance _ _)

theorem Equation.late_mass (h : Equation H B μ Q p C) (hδ : 0 < δ) :
    ∀ᵐ t ∂d.scalarModel.late δ, (∫ z, d.scalarModel.extended p (t,z)) = 1 := by
  filter_upwards [ae_mono (d.scalarModel.late_le hδ.le) h.slices] with t ht
  have hh : (∫ _ : ℝ × ℝ, (1:ℝ) ∂(C t : Measure (ℝ × ℝ))) = 1 := by
    rw [integral_const,probReal_univ,one_smul]
  rw [ht,Model.sliceLaw,integral_withDensity_ofReal _ _
    (Model.slice_measurable h.measurable t).aemeasurable
    (ae_of_all _ fun _ => h.nonnegative _)] at hh
  rw [d.scalarModel.extended_mass]
  simpa only [smul_eq_mul,mul_one] using hh


theorem Sequence.plane_direction (F : Sequence H Y φ) (hu : F.Direction v u)
    (hr : 1 < r) (hδ : 0 < δ) (hb : B.Allows r)
    (hσ : StrictMono σ) (hl : DensityLimit P (fun n => F.density (σ n)) p)
    (hc : Equation H B μ Z.Q p C) :
    DirectionalRegularity (d.scalarModel.late δ) (d.scalarModel.extended p) r v := by
  obtain ⟨E,hE,hg,hgi,ht⟩ := F.direction_budget hu hr hδ hb
  obtain ⟨hp,hn,hs⟩ := hl.strong_late hδ
  have hp0 := d.scalarModel.extended_nonnegative hc.nonnegative
  obtain ⟨_,_,G,hG,hGr,hGi,_,hw,hD,hd,_⟩ :=
    spaceTime_density_root_and_raw_gradient_limit (d.scalarModel.late δ)
      (fun n => d.scalarModel.extended (F.density (σ n))) (d.scalarModel.extended p) hn hp
      (fun n => ae_of_all _ (d.scalarModel.extended_nonnegative (F.nonnegative (σ n))))
      (ae_of_all _ hp0) hs r hr v (fun n => F.rootField u r (σ n))
      (fun n => hg (σ n)) E hE (fun n => hgi (σ n))
      (fun ψ => hσ.tendsto_atTop.eventually (ht ψ))
  have hm := d.scalarModel.extended_measurable hc.measurable
  refine ⟨G,fun w => r * (d.scalarModel.extended p w ^ (1/r)) ^ (r-1) * G w,hG,
    (measurable_const.mul ((hm.pow_const (1/r)).pow_const (r-1))).mul hG,
    fun _ => rfl,hGr,hD,mixed_derivative hr hp hp0 (hc.late_mass hδ) hGi hD,?_⟩
  exact hw.and hd


theorem Sequence.plane_sobolev (F : Sequence H Y φ) (hr : 1 < r) (hδ : 0 < δ)
    (hb : B.Allows r) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hl : DensityLimit P (fun n => F.density (σ n)) p)
    (hc : Equation H B μ Z.Q p C) :
    Sobolev d.scalarModel (d.scalarModel.extended p) δ r := by
  have hp0 := d.scalarModel.extended_nonnegative hc.nonnegative
  refine ⟨density_root_memLp _ _ _ (zero_lt_one.trans hr) (hl.strong_late hδ).1 (ae_of_all _ hp0),
    ?_,F.plane_direction (u := F.X) (Or.inl ⟨rfl,rfl⟩) hr hδ hb hσ hl hc,
    F.plane_direction (u := F.V) (Or.inr ⟨rfl,rfl⟩) hr hδ hb hσ hl hc⟩
  apply (memLp_const (1 : ℝ)).ae_eq
  filter_upwards [hc.late_mass hδ] with t ht
  simp only [abs_of_nonneg (hp0 _),ht]

end
end LSV.Calibration.V5
