/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScorePowers
import LSV.Calibration.V5.ScoreRate

/-!
# Integrated joint score estimate uniform in the finite family
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


theorem Bounds.source_controls (B : Bounds P D) {r : ℝ} (hr : B.Allows r) (t S : ℝ) :
    |t*S|^r ≤ 1 + conjExponent B.h * B.source t S := by
  have hp := (Real.HolderConjugate.conjExponent B.one_lt).symm.lt
  have h : 0 < conjExponent B.h := zero_lt_one.trans hp
  rcases le_total |t*S| 1 with h₁ | h₁
  · exact (Real.rpow_le_one (abs_nonneg _) h₁ (zero_le_one.trans hr.1.le)).trans
      (le_add_of_nonneg_right (mul_nonneg h.le (B.source_nonneg _ _)))
  refine (Real.rpow_le_rpow_of_exponent_le h₁
    (by push_cast; linarith [hr.2.1] : r ≤ (2:ℕ) * conjExponent B.h)).trans ?_
  rw [Real.rpow_natCast_mul (abs_nonneg _),sq_abs,mul_pow,source,mul_div_cancel₀ _ h.ne']
  exact le_add_of_nonneg_of_le zero_le_one
    (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)) h.le)

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (r : ℝ) (S : ℝ × ℝ → ℝ)

def powerMean (z : Inputs d ι) :=
  ∫ y, A.scorePowers φ r z (S (z.1,z.2.2)) y ∂A.law z

theorem powerMean_nonneg (z : Inputs d ι) : 0 ≤ A.powerMean φ r S z := by
  apply integral_nonneg
  intro y
  unfold scorePowers
  positivity

theorem ordinary_measurable :
    Measurable (fun w : Inputs d ι × ℝ => A.ordinary φ w.1 w.2) :=
  (raw_measurable φ).sub ((A.law_measurable (f := rawPrice φ)
    (raw_measurable φ)).comp measurable_fst)

theorem powerMean_measurable (hS : Measurable S) : Measurable (A.powerMean φ r S) := by
  apply A.law_measurable (f := fun z => A.scorePowers φ r z (S (z.1,z.2.2)))
  have ht : Measurable (fun w : Inputs d ι × ℝ => (w.1.1:ℝ)) := by fun_prop
  exact ((ht.mul ((hS.comp (by fun_prop)).add (A.ordinary_measurable φ))).norm.pow_const r).add
    ((ht.mul (A.vertical_measurable φ)).norm.pow_const r)

def totalPower (v : ι → ℝ) (ν : ProbabilityMeasure ℝ) :=
  ∫ x, A.powerMean φ r S (A.input v x) ∂(ν : Measure ℝ)

end Stage
variable {Q : ℝ → ProbabilityMeasure ℝ} {B : Bounds P D}

def ScoreData.powerSource (Y : ScoreData B Q) (r t : ℝ) :=
  2^(r-1)*(1 + conjExponent B.h * ∫ x, B.source t (Y.S (t,x)) ∂(Q t : Measure ℝ))

theorem ScoreData.power_budget (Y : ScoreData B Q) (H : Target d) :
    ∃ L : ℝ, 0 < L ∧ ∀ {r : ℝ}, B.Allows r → ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      ∀ {ι : Type} [Fintype ι] (A : Stage P ι) (φ : ι → smoothCompactTests),
      A.t = t → A.test = (fun i => boundedTest (φ i)) → L ≤ A.L → ∀ v,
      Integrable (fun x => A.powerMean φ r Y.S (A.input v x)) (Q t : Measure ℝ) ∧
      A.totalPower φ r Y.S v (Q t) ≤ Y.powerSource r t + K * A.drain φ v (Q t) := by
  obtain ⟨L,hL,k⟩ := B.integrated_dissipation H Y.q
  refine ⟨max L ((P.rate + 4*P.alpha)*d.T^2),hL.trans_le (le_max_left _ _),?_⟩
  intro r hr
  obtain ⟨C,hC,h⟩ := B.fibre_powers H hr
  let M : ℝ := 2^(r-1)*2^r+1
  let c := H.amin⁻¹ + 1
  have hc : 0 < c := by have := H.amin_pos; unfold c; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M*(C+8*c),by positivity,?_⟩
  filter_upwards [h,k,Y.sections,Y.slices] with t ht kt he hs
  intro ι inst A φ hA hφ hl v
  subst t
  obtain ⟨hl',hL'⟩ := max_le_iff.mp hl
  have hd := (kt A φ rfl hφ hl' v _ he hs).1
  have hu := (A.regular_mean hL' P.growth.1).integrable ⟨A.t,A.ht⟩ v (Q A.t : Measure ℝ)
  have ha : (Q A.t : Measure ℝ) ≪ volume := by
    rw [← Y.q.law A.t A.ht]
    exact withDensity_absolutelyContinuous _ _
  let ν := (Q A.t : Measure ℝ)
  have hj : Integrable (fun _ : ℝ => (1:ℝ)) ν := integrable_const _
  have hi := (hj.fun_add (hs.const_mul (conjExponent B.h))).const_mul ((2:ℝ)^(r-1))
  have hk := ((hd.const_mul (c*A.t^2)).fun_add (hu.const_mul C)).const_mul M
  have hq : ∀ᵐ x ∂ν, A.powerMean φ r Y.S (A.input v x) ≤
      2^(r-1)*(1 + conjExponent B.h * B.source A.t (Y.S (A.t,x))) +
      M * (c*A.t^2*A.dissipationMean φ (A.input v x) +
        C*A.mean (Potential.lift P.R) (A.input v x)) := by
    filter_upwards [ha.ae_le ht] with x hx
    exact (hx A φ rfl hL' v (Y.S (A.t,x))).2.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (B.source_controls hr _ _) (by positivity : 0 ≤ (2:ℝ)^(r-1))) _)
  have hm : Measurable (fun x => A.powerMean φ r Y.S (A.input v x)) :=
    (A.powerMean_measurable φ r Y.S Y.measurable).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hj' : Integrable (fun x => A.powerMean φ r Y.S (A.input v x)) ν := by
    refine (hi.fun_add hk).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hq] with x hx
    rwa [Real.norm_of_nonneg (A.powerMean_nonneg _ _ _ _)]
  refine ⟨hj',(integral_mono_ae hj' (hi.fun_add hk) hq).trans ?_⟩
  rw [integral_add hi hk,integral_const_mul,integral_const_mul,integral_add hj (hs.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_add (hd.const_mul _) (hu.const_mul _),integral_const_mul,integral_const_mul]
  refine add_le_add_right (show M * (c*A.t^2*A.totalDissipation φ v (Q A.t) +
    C*A.budget v (Q A.t) P.R) ≤ M*(C+8*c) * A.drain φ v (Q A.t) from ?_) _
  have hp := A.budget_nonneg (Q A.t) v (f := P.R) fun y hy => zero_le_one.trans
    (P.R_one (w := (A.t,0,y)) ⟨Ioc_subset_Icc_self A.ht,hy⟩)
  have hp' : 0 ≤ A.totalDissipation φ v (Q A.t) :=
    integral_nonneg fun _ => A.dissipation_nonneg φ _
  rw [mul_assoc M,Stage.drain]
  apply mul_le_mul_of_nonneg_left _ hM.le
  linarith only [mul_nonneg hc.le hp,mul_nonneg (mul_nonneg hC.le (sq_nonneg A.t)) hp']

end
end LSV.Calibration.V5
