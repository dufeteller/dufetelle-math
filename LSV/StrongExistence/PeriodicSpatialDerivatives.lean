/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ContinuousSpatialDerivatives
import LSV.StrongExistence.ClassicalCylinderRegularity
import LSV.PlanarAdjointIntegratedMoments
import LSV.GaussianProfileEnvelopeCalculus
import Mathlib.Topology.Order.AtTopBotIxx

/-! Continuity and bounds of genuine periodic derivatives on a single
fundamental rectangle imply the corresponding global spatial facts. -/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace LSV

local notation "Hessian" => (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)
local instance : NormedAddCommGroup Hessian := ContinuousLinearMap.toNormedAddCommGroup

/-- Continuity of a parameter-dependent periodic function extends from a
closed fundamental rectangle to the full spatial plane. -/
theorem continuousOn_of_periodic_cell
    {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]
    {K : Set P} (hK : IsClosed K)
    {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (F : P × (ℝ × ℝ) → E)
    (hF : ContinuousOn F (K ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hpx : ∀ t ∈ K, ∀ y, Function.Periodic (fun x => F (t,(x,y))) Lx)
    (hpy : ∀ t ∈ K, ∀ x, Function.Periodic (fun y => F (t,(x,y))) Ly) :
    ContinuousOn F (K ×ˢ univ) := by
  let cell (L : ℝ) (i : ℤ) := Icc ((i : ℝ)*L) ((i : ℝ)*L+L)
  have hl (L : ℝ) (hL : 0 < L) : LocallyFinite (cell L) :=
    locallyFinite_Icc_of_tendsto
      ((tendsto_mul_const_atTop_of_pos hL).2 tendsto_intCast_atTop_atTop)
      (tendsto_atBot_add_const_right _ L
        ((tendsto_mul_const_atBot_of_pos hL).2 (tendsto_intCast_atBot_iff.2 tendsto_id)))
  let S (i : ℤ × ℤ) := K ×ˢ (cell Lx i.1 ×ˢ cell Ly i.2)
  have hS : LocallyFinite S := by
    intro w
    obtain ⟨U,hU,hUf⟩ := hl Lx hx w.2.1
    obtain ⟨V,hV,hVf⟩ := hl Ly hy w.2.2
    let W := (fun z : P × (ℝ × ℝ) => z.2.1) ⁻¹' U ∩ (fun z => z.2.2) ⁻¹' V
    have hW : W ∈ 𝓝 w := inter_mem
      (continuous_snd.fst.continuousAt.preimage_mem_nhds hU)
      (continuous_snd.snd.continuousAt.preimage_mem_nhds hV)
    refine ⟨W,hW,(hUf.prod hVf).subset ?_⟩
    rintro ⟨i,j⟩ ⟨z,hz,hw⟩
    exact ⟨⟨z.2.1,hz.2.1,hw.1⟩,⟨z.2.2,hz.2.2,hw.2⟩⟩
  have hc : ContinuousOn F (⋃ i, S i) := by
    apply hS.continuousOn_iUnion (fun _ => hK.prod (isClosed_Icc.prod isClosed_Icc))
    intro i
    let shift : P × (ℝ × ℝ) → P × (ℝ × ℝ) :=
      fun w => (w.1,(w.2.1-(i.1 : ℝ)*Lx,w.2.2-(i.2 : ℝ)*Ly))
    have cs : Continuous shift := continuous_fst.prodMk
      ((continuous_snd.fst.sub continuous_const).prodMk (continuous_snd.snd.sub continuous_const))
    have hs : MapsTo shift (S i) (K ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
      intro w hw
      exact ⟨hw.1,⟨sub_nonneg.mpr hw.2.1.1,sub_le_iff_le_add.mpr (by
        linarith [hw.2.1.2])⟩,⟨sub_nonneg.mpr hw.2.2.1,sub_le_iff_le_add.mpr (by
        linarith [hw.2.2.2])⟩⟩
    refine (hF.comp cs.continuousOn hs).congr ?_
    intro w hw
    have px := (hpx w.1 hw.1 (w.2.2-(i.2 : ℝ)*Ly)).sub_int_mul_eq (x := w.2.1) i.1
    have py := (hpy w.1 hw.1 w.2.1).sub_int_mul_eq (x := w.2.2) i.2
    exact (px.trans py).symm
  have cover (L : ℝ) (hL : 0 < L) (x : ℝ) : ∃ i, x ∈ cell L i := by
    refine ⟨toIcoDiv hL 0 x,?_⟩
    have hh := toIcoMod_mem_Ico' hL x
    simp only [toIcoMod,zsmul_eq_mul] at hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  apply hc.mono
  intro w hw
  obtain ⟨i,hi⟩ := cover Lx hx w.2.1
  obtain ⟨j,hj⟩ := cover Ly hy w.2.2
  exact mem_iUnion.mpr ⟨(i,j),⟨hw.1,hi,hj⟩⟩

/-- Translation periods of a spatial function are also periods of its
Fréchet derivative. -/
theorem fderiv_periodic_translation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (z : E)
    (h : Function.Periodic f z) : Function.Periodic (fderiv ℝ f) z := by
  intro x
  have hh : (fun y => f (y+z)) = f := funext h
  rw [← fderiv_comp_add_right z,hh]

/-- The spatial jets of a positive classical density are continuous on
the full periodic extension. -/
theorem ClassicalCalibratedPeriodicSolution.continuousSpatialDerivatives
    {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
    (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)
    (hx : 0 < Lx) (hy : 0 < Ly) (hj : ContinuousSpatialJet p.density T Lx Ly) :
    ContinuousSpatialDerivatives p.density (Icc 0 T) := by
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) :
      Function.Periodic (fun z => p.density (t,z)) (Lx,0) ∧
      Function.Periodic (fun z => p.density (t,z)) (0,Ly) := by
    refine ⟨fun z => ?_,fun z => ?_⟩
    · rcases z with ⟨x,y⟩
      simpa only [Prod.mk_add_mk,add_zero] using (p.periodic t ht).1 y x
    · rcases z with ⟨x,y⟩
      simpa only [Prod.mk_add_mk,add_zero] using (p.periodic t ht).2 x y
  refine ⟨p.spatial_regular,?_,?_,?_⟩
  · exact continuousOn_of_periodic_cell isClosed_Icc hx hy _ p.continuous_density
      (fun t ht => (p.periodic t ht).1) (fun t ht => (p.periodic t ht).2)
  · apply continuousOn_of_periodic_cell isClosed_Icc hx hy _ hj.first
    · intro t ht y x
      simpa only [Prod.mk_add_mk,add_zero] using fderiv_periodic_translation _ _ (hp t ht).1 (x,y)
    · intro t ht x y
      simpa only [Prod.mk_add_mk,add_zero] using fderiv_periodic_translation _ _ (hp t ht).2 (x,y)
  · apply continuousOn_of_periodic_cell isClosed_Icc hx hy _ hj.second
    · intro t ht y x
      simpa only [Prod.mk_add_mk,add_zero] using fderiv_periodic_translation _ _ (fderiv_periodic_translation _ _ (hp t ht).1) (x,y)
    · intro t ht x y
      simpa only [Prod.mk_add_mk,add_zero] using fderiv_periodic_translation _ _ (fderiv_periodic_translation _ _ (hp t ht).2) (x,y)

/-- Recover continuity of the spatial linear and bilinear maps from the
six continuous coordinate jets. -/
theorem continuousSpatialDerivatives_of_periodic_test_jets
    {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (F : ℝ × (ℝ × ℝ) → ℝ)
    (hs : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z => F (t,z)))
    (hp : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => F (t,z)) Lx Ly)
    (hj : ∀ j : Fin 6, ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => F (w.1,z)) j w.2)
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly))) :
    ContinuousSpatialDerivatives F (Icc 0 T) := by
  let S := Icc (0 : ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let J (i : Fin 6) (w : ℝ × (ℝ × ℝ)) := spatialTestJet (fun z => F (w.1,z)) i w.2
  let e₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let e₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let D (w : ℝ × (ℝ × ℝ)) := J 1 w • e₁ + J 2 w • e₂
  let A (w : ℝ × (ℝ × ℝ)) := J 3 w • (e₁.smulRight e₁) +
    J 4 w • (e₁.smulRight e₂ + e₂.smulRight e₁) + J 5 w • (e₂.smulRight e₂)
  have hD (t : ℝ) (x : ℝ × ℝ) : fderiv ℝ (fun y => F (t,y)) x = D (t,x) := by
    apply ContinuousLinearMap.ext
    intro v
    have hu : v=v.1 • ((1 : ℝ),0)+v.2 • (0,(1 : ℝ)) := by ext <;> simp
    let L := fderiv ℝ (fun y => F (t,y)) x
    change L v = D (t,x) v
    calc
      L v = L (v.1 • ((1 : ℝ),0)+v.2 • (0,(1 : ℝ))) := congrArg L hu
      _ = v.1 * L (1,0) + v.2 * L (0,1) := by
        simp only [map_add,map_smul,smul_eq_mul]
      _ = D (t,x) v := by simp [D,J,e₁,e₂,L,spatialTestJet,partialX,partialY]; ring
  have hA (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ × ℝ) :
      fderiv ℝ (fderiv ℝ (fun y => F (t,y))) x = A (t,x) := by
    let f := fun y => F (t,y)
    have h₁ := ((hs t ht).fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).differentiable (by norm_num) x
    have hXX : fderiv ℝ (fderiv ℝ f) x (1,0) (1,0) = J 3 (t,x) := by
      change _ = partialX (partialX f) x
      exact (spatialDirectionalPartial_twice_eq_fderiv f x (1,0) (1,0) h₁).symm
    have hYX : fderiv ℝ (fderiv ℝ f) x (0,1) (1,0) = J 4 (t,x) := by
      change _ = partialY (partialX f) x
      exact (spatialDirectionalPartial_twice_eq_fderiv f x (1,0) (0,1) h₁).symm
    have hYY : fderiv ℝ (fderiv ℝ f) x (0,1) (0,1) = J 5 (t,x) := by
      change _ = partialY (partialY f) x
      exact (spatialDirectionalPartial_twice_eq_fderiv f x (0,1) (0,1) h₁).symm
    have hXY : fderiv ℝ (fderiv ℝ f) x (1,0) (0,1) = J 4 (t,x) :=
      (((hs t ht).contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num) (1,0) (0,1)).trans hYX
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hu : u=u.1 • ((1 : ℝ),0)+u.2 • (0,(1 : ℝ)) := by ext <;> simp
    have hv : v=v.1 • ((1 : ℝ),0)+v.2 • (0,(1 : ℝ)) := by ext <;> simp
    change fderiv ℝ (fderiv ℝ f) x u v = A (t,x) u v
    conv_lhs => rw [hu,hv]
    simp only [map_add,map_smul,add_apply,smul_apply,
      smul_eq_mul,hXX,hYX,hXY,hYY]
    simp [A,e₁,e₂]
    <;> ring
  have hp' {E : Type}
      (G : (ℝ × ℝ) → E) (px : Function.Periodic G (Lx,0)) (py : Function.Periodic G (0,Ly)) :
      (∀ y, Function.Periodic (fun x => G (x,y)) Lx) ∧
        (∀ x, Function.Periodic (fun y => G (x,y)) Ly) := by
    exact ⟨fun y x => by simpa only [Prod.mk_add_mk,add_zero] using px (x,y),
      fun x y => by simpa only [Prod.mk_add_mk,add_zero] using py (x,y)⟩
  have hxy (t : ℝ) (ht : t ∈ Icc 0 T) :
      Function.Periodic (fun z => F (t,z)) (Lx,0) ∧ Function.Periodic (fun z => F (t,z)) (0,Ly) := by
    refine ⟨?_,?_⟩
    · rintro ⟨x,y⟩
      simpa only [Prod.mk_add_mk,add_zero] using (hp t ht).1 y x
    · rintro ⟨x,y⟩
      simpa only [Prod.mk_add_mk,add_zero] using (hp t ht).2 x y
  have hDper (t : ℝ) (ht : t ∈ Icc 0 T) :=
    hp' _ (fderiv_periodic_translation _ _ (hxy t ht).1) (fderiv_periodic_translation _ _ (hxy t ht).2)
  have hAper (t : ℝ) (ht : t ∈ Icc 0 T) :=
    hp' _ (fderiv_periodic_translation _ _ (fderiv_periodic_translation _ _ (hxy t ht).1))
      (fderiv_periodic_translation _ _ (fderiv_periodic_translation _ _ (hxy t ht).2))
  have hd : ContinuousOn D S :=
    ((hj 1).smul continuousOn_const).add ((hj 2).smul continuousOn_const)
  have ha : ContinuousOn A S :=
    (((hj 3).smul (continuousOn_const (c := e₁.smulRight e₁))).add
      ((hj 4).smul (continuousOn_const (c := e₁.smulRight e₂ + e₂.smulRight e₁)))).add
        ((hj 5).smul (continuousOn_const (c := e₂.smulRight e₂)))
  exact ⟨hs,
    continuousOn_of_periodic_cell isClosed_Icc hx hy _ (hj 0) (fun t ht => (hp t ht).1) (fun t ht => (hp t ht).2),
    continuousOn_of_periodic_cell isClosed_Icc hx hy _ (hd.congr (fun w _ => hD w.1 w.2))
      (fun t ht => (hDper t ht).1) (fun t ht => (hDper t ht).2),
    continuousOn_of_periodic_cell isClosed_Icc hx hy _ (ha.congr (fun w hw => hA w.1 hw.1 w.2))
      (fun t ht => (hAper t ht).1) (fun t ht => (hAper t ht).2)⟩


/-- A bound on a closed periodic cell is a bound on the same global
periodic function. -/
theorem periodic_cell_le {E : Type*} [Preorder E]
    {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (F : ℝ × ℝ → E)
    (hpx : ∀ y, Function.Periodic (fun x => F (x,y)) Lx)
    (hpy : ∀ x, Function.Periodic (fun y => F (x,y)) Ly)
    (B : E) (hB : ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, F z ≤ B) (z : ℝ × ℝ) : F z ≤ B := by
  let x := toIcoMod hx 0 z.1
  let y := toIcoMod hy 0 z.2
  have he : F (x,y) = F z :=
    ((hpx y).sub_zsmul_eq (toIcoDiv hx 0 z.1)).trans
      ((hpy z.1).sub_zsmul_eq (toIcoDiv hy 0 z.2))
  rw [← he]
  exact hB _ ⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' hx z.1),
    Ico_subset_Icc_self (toIcoMod_mem_Ico' hy z.2)⟩

/-- On a compact parameter set, a periodic scalar field with continuous
spatial derivatives through order two has one global derivative budget. -/
theorem ContinuousSpatialDerivatives.periodic_global_budget
    {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    {F : P × (ℝ × ℝ) → ℝ} (h : ContinuousSpatialDerivatives F K)
    (hp : ∀ a ∈ K, PeriodicXY (fun z => F (a,z)) Lx Ly) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ K, GaussianProfileDerivativeBound 2 (fun z => F (a,z)) B := by
  let S := K ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let N (w : P × (ℝ × ℝ)) := ‖F w‖ +
    ‖fderiv ℝ (fun z => F (w.1,z)) w.2‖ + ‖fderiv ℝ (fderiv ℝ (fun z => F (w.1,z))) w.2‖
  have hs : IsCompact S := hK.prod (isCompact_Icc.prod isCompact_Icc)
  have hc : ContinuousOn N S := ((h.value.norm.add h.first.norm).add h.second.norm).mono
    (fun _ hw => ⟨hw.1,mem_univ _⟩)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨|B|,abs_nonneg _,fun a ha => ⟨h.spatial a ha,?_⟩⟩
  have hpx : Function.Periodic (fun z => F (a,z)) (Lx,0) := by
    rintro ⟨x,y⟩
    simpa only [Prod.mk_add_mk,add_zero] using (hp a ha).1 y x
  have hpy : Function.Periodic (fun z => F (a,z)) (0,Ly) := by
    rintro ⟨x,y⟩
    simpa only [Prod.mk_add_mk,add_zero] using (hp a ha).2 x y
  have pNorm (z : ℝ × ℝ) (hz : Function.Periodic (fun z => F (a,z)) z) :
      Function.Periodic (fun z => N (a,z)) z := by
    intro w
    have h₁ := fderiv_periodic_translation _ _ hz
    have h₂ := fderiv_periodic_translation _ _ h₁
    simp only [N,hz w,h₁ w,h₂ w]
  have hGlob (z : ℝ × ℝ) : N (a,z) ≤ |B| :=
    periodic_cell_le hx hy (fun z => N (a,z))
      (fun y x => by simpa only [Prod.mk_add_mk,add_zero] using pNorm _ hpx (x,y))
      (fun x y => by simpa only [Prod.mk_add_mk,add_zero] using pNorm _ hpy (x,y)) |B|
      (fun z hz => (le_abs_self _).trans ((hB (a,z) ⟨ha,hz⟩).trans (le_abs_self B))) z
  intro z n hn
  have HH := hGlob z
  dsimp only [N] at HH
  interval_cases n
  · rw [norm_iteratedFDeriv_zero]
    linarith [norm_nonneg (fderiv ℝ (fun z => F (a,z)) z),
      norm_nonneg (fderiv ℝ (fderiv ℝ (fun z => F (a,z))) z)]
  · rw [norm_iteratedFDeriv_one]
    linarith [norm_nonneg (F (a,z)),norm_nonneg (fderiv ℝ (fderiv ℝ (fun z => F (a,z))) z)]
  · rw [spatial_norm_iteratedFDeriv_two]
    linarith [norm_nonneg (F (a,z)),norm_nonneg (fderiv ℝ (fun z => F (a,z)) z)]

end LSV
