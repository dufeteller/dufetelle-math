/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalCalibratedMarginalEquality

/-! Regularity of the spatial derivatives on a closed time cylinder. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV

/-- Spatial differentiation lowers joint regularity by one, including
on the time boundary of the closed cylinder. -/
theorem contDiffOn_spatial_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {m n : ℕ∞ω} (hT : 0 < T) {F : ℝ × E → ℝ}
    (hF : ContDiffOn ℝ n F (Icc 0 T ×ˢ univ)) (hmn : m+1 ≤ n) (v : E) :
    ContDiffOn ℝ m (fun z : ℝ × E => fderiv ℝ (fun x => F (z.1,x)) z.2 v)
      (Icc 0 T ×ˢ univ) := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set E)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hc := (hF.fderivWithin hS hmn).clm_apply (contDiffOn_const (c := ((0 : ℝ),v)))
  apply hc.congr
  intro z hz
  have hn : (1:ℕ∞ω) ≤ n := (show (1:ℕ∞ω) ≤ m+1 by exact le_add_left le_rfl).trans hmn
  have hd := (hF.differentiableOn (ne_of_gt (zero_lt_one.trans_le hn)) z hz).hasFDerivWithinAt
  have hin := hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
  have hm : ∀ᶠ x in 𝓝 z.2, (z.1,x) ∈ S :=
    Eventually.of_forall (fun _ => ⟨hz.1,mem_univ _⟩)
  have hh := hd.comp_hasFDerivAt_of_eq z.2 hin hm (by rfl)
  have he := congrArg (fun L : E →L[ℝ] ℝ => L v) hh.fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using he

/-- A spatial directional derivative of a jointly differentiable function
is continuous up to the two endpoints of a nondegenerate time interval. -/
theorem continuousOn_spatial_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {F : ℝ × E → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc 0 T ×ˢ univ)) (v : E) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ (fun x => F (z.1,x)) z.2 v)
      (Icc 0 T ×ˢ univ) :=
  (contDiffOn_spatial_fderiv (m := 0) hT hF (by simp) v).continuousOn

theorem continuousOn_spatial_fderiv_twice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {F : ℝ × E → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc 0 T ×ˢ univ)) (v w : E) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ (fun x => fderiv ℝ (fun y => F (z.1,y)) x v) z.2 w)
      (Icc 0 T ×ˢ univ) :=
  continuousOn_spatial_fderiv hT (contDiffOn_spatial_fderiv hT hF (by norm_num) v) w

/-- The original smooth, time-dependent periodic coefficients on the closed
cylinder. The spatial periodicity and strict positivity are in the slices. -/
structure SmoothPeriodicCoefficientFamily (d : ℝ → PeriodicLSVCoefficients) (T : ℝ) : Prop where
  price : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ => (d w.1).a w.2) (Icc 0 T ×ˢ univ)
  drift : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ => (d w.1).b w.2) (Icc 0 T ×ˢ univ)
  factor : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ => (d w.1).eta w.2) (Icc 0 T ×ˢ univ)
  variance : ContDiffOn ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2) (Icc 0 T ×ˢ univ)
  correlation : ContDiffOn ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => (d w.1).rho w.2) (Icc 0 T ×ˢ univ)

theorem SmoothPeriodicCoefficientFamily.mixedKernel {d : ℝ → PeriodicLSVCoefficients} {T : ℝ}
    (hd : SmoothPeriodicCoefficientFamily d T) :
    ContDiffOn ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => (d w.1).classicalMixedKernel w.2)
      (Icc 0 T ×ˢ univ) := by
  let S := Icc 0 T ×ˢ (univ : Set (ℝ × ℝ))
  have ha : ContDiffOn ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => (d w.1).a w.2.1) S :=
    hd.price.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)
  have he : ContDiffOn ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => (d w.1).eta w.2.2) S :=
    hd.factor.comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)
  refine (hd.correlation.mul he).mul ((ha.mul hd.variance).sqrt ?_)
  intro w _
  exact (mul_pos ((d w.1).pa w.2.1) ((d w.1).pV w.2)).ne'

/-- The order-one and order-two spatial derivatives of a classical
density are jointly continuous on the closed cylinder. Together with
continuity of the density and spatial differentiability this expresses
the (C^0_t C^2_{x,y}) part of classical regularity. -/
structure ContinuousSpatialJet (F : ℝ × (ℝ × ℝ) → ℝ) (T Lx Ly : ℝ) : Prop where
  first : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => fderiv ℝ (fun z => F (w.1,z)) w.2)
    (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly))
  second : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
    fderiv ℝ (fderiv ℝ (fun z => F (w.1,z))) w.2)
    (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly))

theorem ContinuousSpatialJet.partialX {F : ℝ × (ℝ × ℝ) → ℝ} {T Lx Ly : ℝ}
    (h : ContinuousSpatialJet F T Lx Ly) :
    ContinuousOn (fun w : ℝ × (ℝ × ℝ) => LSV.partialX (fun z => F (w.1,z)) w.2)
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) :=
  h.first.clm_apply continuousOn_const

theorem ContinuousSpatialJet.partialY {F : ℝ × (ℝ × ℝ) → ℝ} {T Lx Ly : ℝ}
    (h : ContinuousSpatialJet F T Lx Ly) :
    ContinuousOn (fun w : ℝ × (ℝ × ℝ) => LSV.partialY (fun z => F (w.1,z)) w.2)
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) :=
  h.first.clm_apply continuousOn_const

end LSV
