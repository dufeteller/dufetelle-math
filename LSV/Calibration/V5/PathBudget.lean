/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Bracket

/-!
# Integrable bracket estimate for any two copies of the selected law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (cylinderPoint measurable_cylinderPoint pathHorizon)
open scoped ContDiff
variable {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {Q : ℝ → ProbabilityMeasure ℝ} {S : Solution A B μ Q}

variable {δ K : ℝ} {L : Set ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {X Y : Ω → Paths d.T}

open Equation.PathLaw

theorem Selected.occupation_test (h : Selected S) (k : ℝ × ℝ → ℝ)
    (hk : Measurable k) (hi : Integrable (fun w => k w*(d.a w*h.q.q w)) d.scalarModel.base)
    (h₀ : ∀ w, 0 ≤ k w) :
    Integrable (fun w : Point => |d.variance S.p w| * k (w.1,w.2.1)) (d.scalarModel.occupation S.p) := by
  let f (z : Cylinder) := k z.1 * (d.effective S.p z*S.p z)
  have hf : Measurable f := (hk.comp measurable_fst).mul
    ((d.measurable_effective S.equation.measurable).mul S.equation.measurable)
  have hj : Integrable f d.scalarModel.cylinder := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact h.projection.mono fun w hw => hw.1.const_mul (k w)
    refine hi.congr ?_
    have he := Measure.ae_ae_of_ae_prod d.scalarModel.ae_domain
    filter_upwards [h.projection,he] with w hw he'
    rw [← hw.2,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he'] with y hy
    exact (Real.norm_of_nonneg (mul_nonneg (h₀ _)
      (mul_nonneg (d.effective_positive A S.p (z := (w,y)) hy).le (S.equation.nonnegative _)))).symm
  have hm := (((d.measurable_effective S.equation.measurable).comp measurable_cylinderPoint).norm).mul
    (hk.comp (measurable_fst.prodMk measurable_snd.fst))
  apply (d.scalarModel.integrable_occupation S.equation.measurable S.equation.nonnegative _ hm).mpr
  refine hj.congr ?_
  filter_upwards [d.scalarModel.ae_domain] with z hz
  change k z.1 * (d.effective S.p z * S.p z) =
    ‖d.effective S.p z‖ * k z.1 * S.p z
  rw [Real.norm_of_nonneg (d.effective_positive A S.p hz).le]
  ring

theorem Selected.cut_budget (h : Selected S) (hδ : 0 < δ)
    (G : ℝ × ℝ → ℝ) (hm : Measurable G) (hn : ∀ w, 0 ≤ G w)
    (hi : Integrable G ((volume.restrict (Icc δ d.T)).prod (volume.restrict (Icc (-K) K)))) :
    ∃ k : ℝ × ℝ → ℝ, Measurable k ∧ (∀ w, 0 ≤ k w) ∧
      (∀ t ∈ Icc δ d.T, ∀ x ∈ Icc (-K) K, k (t,x) = G (t,x)) ∧
      Integrable (fun w : Point => |d.variance S.p w| * k (w.1,w.2.1)) (d.scalarModel.occupation S.p) := by
  let J := Icc δ d.T ×ˢ Icc (-K) K
  let k := J.indicator G
  have hJ : MeasurableSet J := measurableSet_Icc.prod measurableSet_Icc
  have hk : Measurable k := hm.indicator hJ
  have hk₀ : ∀ w, 0 ≤ k w := fun w => indicator_nonneg (fun z _ => hn z) w
  refine ⟨k,hk,hk₀,fun t ht x hx => indicator_of_mem (show (t,x) ∈ J from ⟨ht,hx⟩) G,
    h.occupation_test k hk ?_ hk₀⟩
  have hki : Integrable k d.scalarModel.base := by
    rw [Measure.prod_restrict] at hi
    have hu : Integrable k volume := (integrable_indicator_iff hJ).mpr hi
    exact hu.mono_measure Measure.restrict_le_self
  obtain ⟨C,hC,hq⟩ := h.q.bound
  have hA := A.amax_pos.le
  refine (hki.mul_const (A.amax * (C / sqrt δ))).mono'
    (hk.mul (d.ma.mul h.q.measurable)).aestronglyMeasurable ?_
  refine ae_of_all _ ?_
  rintro ⟨t,x⟩
  by_cases hw : (t,x) ∈ J
  · have ht : t ∈ Ioc 0 d.T := ⟨hδ.trans_le hw.1.1,hw.1.2⟩
    have ha := A.bounds t ⟨ht.1.le,ht.2⟩ x
    have hp := h.q.positive t ht x
    rw [Real.norm_of_nonneg (mul_nonneg (hk₀ _) (mul_nonneg (A.amin_pos.le.trans ha.1) hp.le))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ha.2 ((hq _ ht _).trans
      (div_le_div_of_nonneg_left hC.le (Real.sqrt_pos.mpr hδ)
        (Real.sqrt_le_sqrt hw.1.1))) hp.le hA) (hk₀ _)
  simp [k,hw]

def Data.observe (d : Data) (X : Ω → Paths d.T) (w : ℝ × Ω) :=
  sample d (w.1,X w.2)

theorem Data.observe_measurable (d : Data) {X : Ω → Paths d.T} (hx : Measurable X) :
    Measurable (d.observe X) := (sample_measurable d).comp
      (measurable_fst.prodMk (hx.comp measurable_snd))

theorem Solution.path_map (S : Solution A B μ Q) (hx : Measurable X)
    (hl : HasLaw X (S.law : Measure (Paths d.T)) ν) :
    MeasurePreserving (d.observe X) (d.scalarModel.clock.prod ν) (d.scalarModel.occupation S.p) := by
  have hp : MeasurePreserving X ν (S.law : Measure (Paths d.T)) := ⟨hx,hl.map_eq⟩
  have hh : MeasurePreserving (sample d) (d.scalarModel.clock.prod (S.law : Measure (Paths d.T)))
      (d.scalarModel.occupation S.p) := ⟨sample_measurable d,S.density.trans (d.scalarModel.occupation_extended S.equation.measurable).symm⟩
  exact hh.comp ((MeasurePreserving.id d.scalarModel.clock).prod hp)


omit [IsProbabilityMeasure ν] in
theorem Solution.ae_slice (S : Solution A B μ Q) (hx : Measurable X)
    (hl : HasLaw X (S.law : Measure (Paths d.T)) ν) :
    ∀ᵐ s ∂d.scalarModel.clock, (ν.map (fun o => (d.observe X (s,o)).2)) ≪ d.scalarModel.plane := by
  filter_upwards [S.equation.slices,d.scalarModel.ae_clock] with s hs hs'
  let t := scalarTimeClamp d.T d.T_pos.le s
  have ht : t = ⟨s,hs'.1.le,hs'.2⟩ :=
    Subtype.ext (scalarTimeClamp_value _ _ _ ⟨hs'.1.le,hs'.2⟩)
  change ν.map ((fun z : Paths d.T => z t) ∘ X) ≪ _
  rw [← Measure.map_map (ContinuousMap.measurable_eval t) hx,hl.map_eq,ht,
    S.path.marginal,hs]
  exact withDensity_absolutelyContinuous _ _

/-- This transfer uses the two separate one-time laws only. -/
theorem Selected.path_budget (h : Selected S)
    (hx : Measurable X) (hy : Measurable Y)
    (hX : HasLaw X (S.law : Measure (Paths d.T)) ν)
    (hY : HasLaw Y (S.law : Measure (Paths d.T)) ν)
    (hfactor : ∀ᵐ o ∂ν, ∀ t, (X o t).2 = (Y o t).2)
    (s t : Icc (0:ℝ) d.T) (hs : 0 < s.val) (hK : 0 < K)
    (hl : IsCompact L) (hi : L ⊆ d.I)
    (τ : Ω → Icc (0:ℝ) d.T) (hm : Measurable τ)
    (hbound : ∀ᵐ o ∂ν, ∀ u : Icc (0:ℝ) d.T, 0 < u.val → u ≤ τ o →
      (X o u).2 ∈ L ∧ (X o u).1 ∈ Icc (-K) K ∧ (Y o u).1 ∈ Icc (-K) K) :
    ∃ G : Ω × ℝ → ℝ, Integrable G (ν.prod (volume.restrict (Ioc s.val t.val))) ∧
      ∀ᵐ w ∂ν.prod (volume.restrict (Ioc s.val t.val)), 0 ≤ G w ∧
        (w.2 ≤ (τ w.1).val →
          let u := scalarTimeClamp d.T d.T_pos.le w.2
          (d.cash S.p (u.val,X w.1 u) - d.cash S.p (u.val,Y w.1 u))^2 ≤
            |exp (X w.1 u).1 - exp (Y w.1 u).1| * G w) := by
  obtain ⟨g,hg,h₀,hg',he⟩ := h.bracket hs hK hl hi
  obtain ⟨k,hk,hk₀,heq,hint⟩ := h.cut_budget hs g hg h₀ hg'
  let f (z : Point) := |d.variance S.p z| * k (z.1,z.2.1)
  have hf : Measurable f := (((d.measurable_effective S.equation.measurable).comp measurable_cylinderPoint).norm).mul
    (hk.comp (measurable_fst.prodMk measurable_snd.fst))
  let G (w : ℝ × Ω) := f (d.observe X w) + f (d.observe Y w)
  have hG : Measurable G := (hf.comp (d.observe_measurable hx)).add (hf.comp (d.observe_measurable hy))
  let m := (volume : Measure ℝ).restrict (Ioc s.val t.val)
  have hsub : m ≤ volume.restrict (Icc s.val d.T) :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl t.2.2)) le_rfl
  have hm' : m ≤ d.scalarModel.clock := segment s t
  have hu : Integrable G (m.prod ν) :=
    (((S.path_map hx hX).integrable_comp_of_integrable hint).fun_add
     ((S.path_map hy hY).integrable_comp_of_integrable hint)).mono_measure
      (Measure.prod_mono hm' le_rfl)
  let a := fun w => d.cash S.p (d.observe X w)
  let b := fun w => d.cash S.p (d.observe Y w)
  let D := fun w => |exp (d.observe X w).2.1 - exp (d.observe Y w).2.1|
  have hd : Measurable D := ((d.observe_measurable hx).snd.fst.exp.sub
    (d.observe_measurable hy).snd.fst.exp).norm
  have hu' : ∀ᵐ w ∂m.prod ν, w.1 ≤ (τ w.2).val → (a w - b w)^2 ≤ D w * G w := by
    have h₁ := (d.cash_measurable S.equation.measurable).comp (d.observe_measurable hx)
    have h₂ := (d.cash_measurable S.equation.measurable).comp (d.observe_measurable hy)
    have hset : MeasurableSet {w : ℝ × Ω | w.1 ≤ (τ w.2).val → (a w-b w)^2 ≤ D w * G w} := by
      simp only [imp_iff_not_or]
      exact (measurableSet_le measurable_fst ((measurable_subtype_coe.comp hm).comp measurable_snd)).compl.union
        (measurableSet_le ((h₁.sub h₂).pow_const 2) (hd.mul hG))
    apply (Measure.ae_prod_iff_ae_ae hset).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono hsub he,
      ae_mono hm' (S.ae_slice hx hX),ae_mono hm' (S.ae_slice hy hY)] with u hst he' hx' hy'
    obtain ⟨E,hE,hgood⟩ := he'
    let r := scalarTimeClamp d.T d.T_pos.le u
    have hr : r.val = u := scalarTimeClamp_value _ _ _ ⟨s.2.1.trans hst.1.le,hst.2.trans t.2.2⟩
    have hux : ∀ᵐ o ∂ν, X o r ∈ E :=
      ae_of_ae_map ((ContinuousMap.measurable_eval r).comp hx).aemeasurable (hx'.ae_le hE)
    have huy : ∀ᵐ o ∂ν, Y o r ∈ E :=
      ae_of_ae_map ((ContinuousMap.measurable_eval r).comp hy).aemeasurable (hy'.ae_le hE)
    filter_upwards [hux,huy,hbound,hfactor] with o hxE hyE hb hf' hut
    have hr' : r ≤ τ o := show r.val ≤ _ by rw [hr]; exact hut
    obtain ⟨hL,h₁,h₂⟩ := hb r (hr.symm ▸ (hs.trans hst.1)) hr'
    have hst' : u ∈ Icc s.val d.T := ⟨hst.1.le,hst.2.trans t.2.2⟩
    have hxy : Y o r = ((Y o r).1,(X o r).2) := Prod.ext rfl (hf' r).symm
    have hv := hgood (X o r).2 hL (X o r).1 (Y o r).1 hxE (by rw [← hxy]; exact hyE) h₁ h₂
    rw [← heq _ hst' _ h₁,← heq _ hst' _ h₂,← hxy] at hv
    exact hv
  refine ⟨G ∘ Prod.swap,Measure.measurePreserving_swap.integrable_comp_of_integrable hu,?_⟩
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae hu',
    Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ u ∂m, u ∈ Ioc s.val t.val from
      ae_restrict_mem measurableSet_Ioc)] with w hw hw'
  refine ⟨add_nonneg (mul_nonneg (abs_nonneg _) (hk₀ _)) (mul_nonneg (abs_nonneg _) (hk₀ _)),?_⟩
  intro ht u
  have hr : u.val = w.2 := scalarTimeClamp_value _ _ _ ⟨s.2.1.trans hw'.1.le,hw'.2.trans t.2.2⟩
  rw [hr]
  exact hw ht

end
end LSV.Calibration.V5
