/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalCompactLeibniz
import LSV.PeriodicSpaceTimeTests

/-! Classical differentiation in time of relative entropy on the compact
cylinder. Only continuity of the time derivatives on the original cylinder
is used. -/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace LSV

/-- Local Leibniz differentiation on a compact integration domain.
The time derivative is required only near the time being tested. -/
theorem hasDerivAt_integral_compact_local {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (ν : Measure Z)
    {R : Set Z} (hc : IsCompact R) (hm : MeasurableSet R) [IsFiniteMeasure (ν.restrict R)]
    (F D : ℝ × Z → ℝ) {l r t : ℝ} (hl : l < t) (hr : t < r)
    (hF : ContinuousOn F (Icc l r ×ˢ R)) (hD : ContinuousOn D (Icc l r ×ˢ R))
    (hd : ∀ s ∈ Icc l r, ∀ z ∈ R, HasDerivAt (fun u => F (u,z)) (D (s,z)) s) :
    HasDerivAt (fun s => ∫ z in R, F (s,z) ∂ν) (∫ z in R, D (t,z) ∂ν) t := by
  have hs : ∀ᶠ s in 𝓝 t, s ∈ Icc l r := Icc_mem_nhds hl hr
  have ht : t ∈ Icc l r := ⟨hl.le,hr.le⟩
  have hFs (s : ℝ) (hs : s ∈ Icc l r) : ContinuousOn (fun z => F (s,z)) R :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hs,hz⟩)
  have hDt : ContinuousOn (fun z => D (t,z)) R :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨ht,hz⟩)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn hD
  have hFi : IntegrableOn (fun z => F (t,z)) R ν := by
    obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (hFs t ht)
    exact (integrable_const A).mono' ((hFs t ht).aestronglyMeasurable hm)
      ((ae_restrict_mem hm).mono hA)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν.restrict R) (bound := fun _ => B) hs
    (hs.mono (fun s hs => (hFs s hs).aestronglyMeasurable hm)) hFi
    (hDt.aestronglyMeasurable hm)
    ((ae_restrict_mem hm).mono (fun z hz s hs => hB (s,z) ⟨hs,hz⟩))
    (integrable_const B)
    ((ae_restrict_mem hm).mono (fun z hz s hs => hd s hs z hz))).2

/-- A local compact Leibniz rule using the actual spatial rectangle measure. -/
theorem hasDerivAt_integral_rectangle_local
    (F D : ℝ × (ℝ × ℝ) → ℝ) {Lx Ly l r t : ℝ}
    (hl : l < t) (hr : t < r)
    (hF : ContinuousOn F (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hD : ContinuousOn D (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hd : ∀ s ∈ Icc l r, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
      HasDerivAt (fun u => F (u,z)) (D (s,z)) s) :
    HasDerivAt (fun s => ∫ z, F (s,z) ∂rectangleMeasure Lx Ly)
      (∫ z, D (t,z) ∂rectangleMeasure Lx Ly) t := by
  let R := Icc (0:ℝ) Lx ×ˢ Icc (0:ℝ) Ly
  have he : rectangleMeasure Lx Ly = (volume : Measure (ℝ × ℝ)).restrict R :=
    Measure.prod_restrict _ _
  let _ : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict R) := by
    rw [← he]
    infer_instance
  rw [he]
  exact hasDerivAt_integral_compact_local volume (isCompact_Icc.prod isCompact_Icc)
    (measurableSet_Icc.prod measurableSet_Icc) F D hl hr hF hD hd

/-- The time derivative of a classical marginal is obtained by
integrating the original density equation in the factor coordinate. -/
theorem classical_marginal_hasDerivAt (p D : ℝ × (ℝ × ℝ) → ℝ)
    {Lx Ly l r t x : ℝ} (hl : l < t) (hr : t < r) (hx : x ∈ Icc 0 Lx)
    (hp : ContinuousOn p (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hD : ContinuousOn D (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hd : ∀ s ∈ Icc l r, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
      HasDerivAt (fun u => p (u,z)) (D (s,z)) s) :
    HasDerivAt (fun s => ∫ y in Icc 0 Ly, p (s,(x,y))) (∫ y in Icc 0 Ly, D (t,(x,y))) t := by
  let e := fun z : ℝ × ℝ => (z.1,(x,z.2))
  have he : Continuous e := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have heR : MapsTo e (Icc l r ×ˢ Icc 0 Ly) (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) :=
    fun z hz => ⟨hz.1,hx,hz.2⟩
  exact hasDerivAt_integral_compact_local (volume : Measure ℝ) isCompact_Icc measurableSet_Icc
    (p ∘ e) (D ∘ e) hl hr (hp.comp he.continuousOn heR) (hD.comp he.continuousOn heR)
    (fun s hs y hy => hd s hs (x,y) ⟨hx,hy⟩)

/-- The classical time derivative of (R=\int p_1\log(p_1/p_2)).
The proof is local in time and requires no extension of positivity
beyond the interval of the two classical solutions. -/
theorem relative_entropy_classical_time_derivative (p₁ p₂ D₁ D₂ : ℝ × (ℝ × ℝ) → ℝ)
    {Lx Ly l r t : ℝ} (hl : l < t) (hr : t < r)
    (hp₁ : ContinuousOn p₁ (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hp₂ : ContinuousOn p₂ (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hD₁ : ContinuousOn D₁ (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hD₂ : ContinuousOn D₂ (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (h₁ : ∀ w ∈ Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly), 0 < p₁ w)
    (h₂ : ∀ w ∈ Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly), 0 < p₂ w)
    (d₁ : ∀ s ∈ Icc l r, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, HasDerivAt (fun u => p₁ (u,z)) (D₁ (s,z)) s)
    (d₂ : ∀ s ∈ Icc l r, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, HasDerivAt (fun u => p₂ (u,z)) (D₂ (s,z)) s) :
    HasDerivAt (fun s => ∫ z, p₁ (s,z)*Real.log (p₁ (s,z)/p₂ (s,z)) ∂rectangleMeasure Lx Ly)
      (∫ z, D₁ (t,z)*(1+Real.log (p₁ (t,z)/p₂ (t,z)))-p₁ (t,z)/p₂ (t,z)*D₂ (t,z)
        ∂rectangleMeasure Lx Ly) t := by
  have hP := hp₁.div hp₂ (fun w hw => (h₂ w hw).ne')
  have hL := hP.log (fun w hw => (div_pos (h₁ w hw) (h₂ w hw)).ne')
  apply hasDerivAt_integral_rectangle_local _ _ hl hr (hp₁.mul hL)
    ((hD₁.mul (continuousOn_const.add hL)).sub (hP.mul hD₂))
  intro s hs z hz
  have h₁' := h₁ (s,z) ⟨hs,hz⟩
  have h₂' := h₂ (s,z) ⟨hs,hz⟩
  have hlog := log_quotient_derivative _ _ _ _ _ (d₁ s hs z hz) (d₂ s hs z hz) h₁' h₂'
  convert (d₁ s hs z hz).mul hlog using 1
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply]
  field_simp [h₁'.ne',h₂'.ne']
  ring

end LSV
