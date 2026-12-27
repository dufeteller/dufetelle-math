/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Drivers
import LSV.StrongExistence.PlanarOneSidedUniqueness

/-!
# Pathwise comparison up to exhaustion of the open factor interval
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

open OriginalLSVCoefficientValues

def LocalFactorBounds (d : Data) : Prop :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ d.I →
    ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ ∀ t ∈ Ioc 0 d.T,
      (∀ z : ℝ × ℝ, z.2 ∈ K → d.factorRow.BoundedAt A t z) ∧
      ∀ x y : ℝ × ℝ, x.2 ∈ K → y.2 ∈ K →
        2*(x.2-y.2)*(d.factorRow.drift (t,x)-d.factorRow.drift (t,y)) +
          ((d.factorRow.diffusion₁ (t,x)-d.factorRow.diffusion₁ (t,y))^2 +
           (d.factorRow.diffusion₂ (t,x)-d.factorRow.diffusion₂ (t,y))^2) ≤ L*(x.2-y.2)^2

theorem LocalFactorBounds.unique (h : LocalFactorBounds d) : FactorUnique d μ := by
  intro Ω _ ν _ ℱ W X Y hw hX hY hXI hYI hDX hDY hx hy _ h₀
  let ℱc := relativeCompletedFiltration ν ℱ
  have hc : relativeCompletedFiltration ν ℱc = ℱc := relativeCompletedFiltration_idempotent _ _
  have hx' : StronglyAdapted ℱc (fun t o => X o t) :=
    fun t => (hX t).mono (le_relativeCompletedFiltration ν ℱ t)
  have hy' : StronglyAdapted ℱc (fun t o => Y o t) :=
    fun t => (hY t).mono (le_relativeCompletedFiltration ν ℱ t)
  have hc₁ (o : Ω) := continuous_fst.comp (W o).continuous
  have hc₂ (o : Ω) := continuous_snd.comp (W o).continuous
  have he {Z : Ω → Paths d.T} (ha : StronglyAdapted ℱ (fun t o => Z o t))
      (hs : FactorEquation d ν ℱ Z W) : FactorEquation d ν ℱc Z W :=
    HasTwoDriverCoordinate.pullback (d := pathHorizon d.T) (hT := d.T_pos)
      (X := Z) (μ := ν) ν ℱc hc ha hw.first.stronglyAdapted hw.second.stronglyAdapted hc₁ hc₂
      hs id measurable_id ⟨aemeasurable_id,Measure.map_id⟩
      (fun t => (measurable_id.mono (le_relativeCompletedFiltration ν ℱ t) le_rfl))
      hw.first.relativeCompleted hw.second.relativeCompleted hc₁ hc₂
      (ae_of_all _ fun _ _ => rfl) (ae_of_all _ fun _ _ => rfl)
  have hr := brownian_product_martingale_of_vector_increments ν ℱ _ _ hw.first hw.second
    (fun s t hst => ⟨hw.independent s t hst,hw.increments s t hst⟩)
  obtain ⟨α,hα,_,eα,_,_,kα⟩ :=
    exists_open_factor_localizers d.T_pos.le ν ℱc X Y hx' hy' d.I d.isOpen hXI
  obtain ⟨β,hβ,_,eβ,_,_,kβ⟩ :=
    exists_open_factor_localizers d.T_pos.le ν ℱc Y X hy' hx' d.I d.isOpen hYI
  let χ (n : ℕ) (o : Ω) := min (α n o) (β n o)
  have hstop (n : ℕ) : ∀ᵐ o ∂ν, ∀ t,
      (X o (min t (χ n o))).2 = (Y o (min t (χ n o))).2 := by
    let τ := χ n
    have hτ : IsStoppingTime ℱc (fun o => (τ o : WithTop (Icc (0:ℝ) d.T))) := by
      simpa only [τ,χ,WithTop.coe_min] using (hα n).min (hβ n)
    let R : ℝ := n+1
    have hR : 0 < R := by unfold R; positivity
    let K := factorDomainCompact d.I R
    obtain ⟨A,L,hA,hL,hb⟩ := h K (factorDomainCompact_isCompact ..)
      (factorDomainCompact_subset d.isOpen hR)
    have hS : ∀ᵐ o ∂ν, ∀ t,
        |(X o (min t (τ o))).2 - (Y o (min t (τ o))).2| ≤ 2*R := by
      filter_upwards [h₀,kα n,kβ n] with o h0 h1 h2 t
      let u := min t (τ o)
      change |(X o u).2-(Y o u).2| ≤ 2*R
      by_cases hu : 0 < u.val
      · have hu' : u ≤ τ o := min_le_right _ _
        have h1' : |(X o u).2| ≤ R := abs_le.mpr (h1 u hu (hu'.trans (min_le_left ..))).1
        have h2' : |(Y o u).2| ≤ R := abs_le.mpr (h2 u hu (hu'.trans (min_le_right ..))).1
        exact (abs_sub _ _).trans ((add_le_add h1' h2').trans_eq (by ring))
      · rw [show u = origin d from Subtype.ext (le_antisymm (le_of_not_gt hu) u.2.1),
          h0,sub_self,abs_zero]
        positivity
    let clamp := scalarTimeClamp d.T d.T_pos.le
    have hK : ∀ᵐ z : Ω × ℝ ∂ν.prod (volume.restrict (Ioc 0 d.T)), z.2 ≤ (τ z.1).val →
        (X z.1 (clamp z.2)).2 ∈ K ∧ (Y z.1 (clamp z.2)).2 ∈ K := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (kα n),
        Measure.quasiMeasurePreserving_fst.ae (kβ n),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z h1 h2 hz ht
      have hev : (clamp z.2).val = z.2 := scalarTimeClamp_value _ _ _ (Ioc_subset_Icc_self hz)
      have hu : clamp z.2 ≤ τ z.1 := hev.le.trans ht
      have hp : 0 < (clamp z.2).val := hz.1.trans_eq hev.symm
      exact ⟨h1 _ hp (hu.trans (min_le_left ..)),h2 _ hp (hu.trans (min_le_right ..))⟩
    obtain ⟨F,hF,hg⟩ := HasTwoDriverCoordinate.stopped_difference_of_integrable
      (d := pathHorizon d.T) (hT := d.T_pos) hc d.factorRow Prod.snd continuous_snd
      X Y hx' hy' _ _ hw.first.relativeCompleted hw.second.relativeCompleted hc₁ hc₂
      (martingale_relativeCompleted_of_isFiniteMeasure ν ℱ _ hr)
      (he (Z := X) hX hx) (he (Z := Y) hY hy) hDX hDY τ hτ (2*R) A (by positivity) hA hS (by
        filter_upwards [hK,Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
          with z hk hz ht
        exact ⟨(hb _ hz).1 _ (hk ht).1,(hb _ hz).1 _ (hk ht).2⟩)
    have hT := d.T_pos
    have hf0 : ∀ᵐ o ∂ν, F.state (origin d) o = 0 ∧ F.state (origin d) o = 0 := by
      filter_upwards [h₀] with o ho
      simp only [hF,and_self]
      erw [min_eq_left (show origin d ≤ τ o from (τ o).2.1), ho,sub_self]
    have hz := bounded_planar_difference_zero d.T_pos.le (by positivity) (by positivity) F F
      (fun _ => L) (integrableOn_const (by simp)) hf0 (by
        filter_upwards [hK,Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
          with z hk hz
        obtain ⟨hd,hq⟩ := hg z.2 hz z.1
        rw [hd,hq]
        by_cases ht : z.2 ≤ (τ z.1).val
        · have hu : clamp z.2 ≤ τ z.1 :=
            (scalarTimeClamp_value _ _ _ (Ioc_subset_Icc_self hz)).le.trans ht
          simp only [stoppedBracketDensity,indicator_of_mem (show z.2 ∈ Iic (τ z.1).val from ht),
            mul_one,hF]
          erw [min_eq_left hu]
          rw [mul_add L]
          exact add_le_add ((hb _ hz).2 _ _ (hk ht).1 (hk ht).2) ((hb _ hz).2 _ _ (hk ht).1 (hk ht).2)
        · simp only [stoppedBracketDensity,indicator_of_notMem
            (show z.2 ∉ Iic (τ z.1).val from ht),mul_zero,add_zero]
          positivity)
    filter_upwards [hz] with o ho t
    have ht := (ho t).1
    rw [hF] at ht
    exact sub_eq_zero.mp ht
  filter_upwards [ae_all_iff.2 hstop,eα,eβ] with o ho ha hb t
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  let n := max a b
  have ht : t ≤ χ n o := le_min (t.2.2.trans_eq (ha _ (le_max_left a b)).symm)
    (t.2.2.trans_eq (hb _ (le_max_right a b)).symm)
  simpa only [min_eq_left ht] using ho n t


end
end LSV.Calibration.V5
