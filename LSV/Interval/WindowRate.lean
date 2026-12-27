/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FibreRate
import LSV.Interval.GalerkinExistence
import LSV.Interval.JointSource

/-!
# The scalar average of the corrected rate

Every identity here is for the prescribed scalar marginal. The
correction is integrable as a whole by compact support of its
primitive. Its individual summands are not needed separately.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D} {H : Target d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ}

namespace Window
variable (W : Window P ι) (φ : ι → InteriorTest d) (hφ : W.test = fun i => (φ i).bounded)
  (v : ι → ℝ) {t : ℝ} (ht : t ∈ Icc W.τ d.T)

include ht hφ in
theorem rate_average (B : Bounds P D) (H : Target d) (Q : ℝ → ProbabilityMeasure ℝ) :
    Integrable ((W.family t).fibreRate φ v) (Q t : Measure ℝ) ∧
    (∫ x, (W.family t).fibreRate φ v x ∂(Q t : Measure ℝ)) =
      W.power Q φ (W.frozenRate Q) t v := by
  let A := W.family t
  have he : A.t = t := W.time_eq ht
  obtain ⟨hc,hg⟩ := W.control φ hφ
  have hj : Integrable (fun x => d.a (A.t,x)/2*A.spatial v x) (Q t : Measure ℝ) := by
    refine (hg.integrable (Q t) t v).bdd_mul
      ((d.ma.comp (measurable_const.prodMk measurable_id)).div_const _).aestronglyMeasurable
      (c := H.amax/2) (ae_of_all _ fun x => ?_)
    rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (H.abs_le _ A.ht x) (by norm_num)
  have he' : A.timePart v = fun x => W.temporal (t,v,x) :=
    funext fun x => (W.temporal_formula (t,v,x)).symm
  have hk : Integrable (A.timePart v) (Q t : Measure ℝ) := he'.symm ▸ hc.integrable (Q t) t v
  have hi (i : ι) := ((W.generator_action Q B H φ t v i).1).const_mul (v i)
  have hs : Integrable (A.actionMean φ v) (Q t : Measure ℝ) :=
    integrable_finsetSum _ fun i _ => hi i
  refine ⟨hs.sub (hj.fun_add hk),?_⟩
  change (∫ x, A.actionMean φ v x - (d.a (A.t,x)/2*A.spatial v x + A.timePart v x)
    ∂(Q t : Measure ℝ)) = _
  rw [integral_sub hs (hj.fun_add hk),integral_add hj hk,he',he]
  unfold Family.actionMean
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul]
  rfl

include ht hφ in
theorem corrected_average (Z : ScalarRealization H μ) (h : B.PriceTime t)
    (ha : SectionDerivative univ (fun x => d.a (t,x)) (fun x => H.ax (t,x))) :
    let r := fun x => (W.family t).correctedRate φ v D H x (Z.density.score (t,x))
    Integrable r (Z.Q t : Measure ℝ) ∧
    (∫ x, r x ∂(Z.Q t : Measure ℝ)) = W.power Z.Q φ (W.frozenRate Z.Q) t v := by
  let A := W.family t
  have he : A.t = t := W.time_eq ht
  have ht' : A.t ∈ Ioc 0 d.T := by rw [he]; exact W.live ht
  have h' : B.PriceTime A.t := by rw [he]; exact h
  have ha' : SectionDerivative univ (fun x => d.a (A.t,x)) (fun x => H.ax (A.t,x)) := by
    rw [he]; exact ha
  have hh := A.price_parts φ hφ v Z ht' h' ha'
  dsimp only at hh
  rw [he] at hh
  obtain ⟨hi,hj⟩ := W.rate_average φ hφ v ht B H Z.Q
  refine ⟨hi.sub (hh.1.const_mul _),?_⟩
  dsimp only [Family.correctedRate]
  rw [integral_sub hi (hh.1.const_mul _),integral_const_mul,hh.2,mul_zero,sub_zero,hj]

include ht in
theorem conditional_integrable (q : PriceDensity d.T Q) (θ : ℝ → ι → ℝ)
    (g : ℝ × ℝ → ℝ)
    (hi : Integrable (fun z => Model.slice (W.joint q θ) t z * g z) d.plane) :
    Integrable (W.conditional θ t g) (Q t : Measure ℝ) := by
  rw [← q.law t (W.live ht),integrable_withDensity_iff_integrable_smul₀'
    (q.continuous _ (W.live ht)).measurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hi.integral_prod_left.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [smul_eq_mul,ENNReal.toReal_ofReal (q.positive _ (W.live ht) x).le]
  exact W.fibre_average q θ ht g x

end Window
end
end LSV.Interval
