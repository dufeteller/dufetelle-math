/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.WeightedFields
import LSV.Interval.ScalarConstruction

/-!
# Window-independent speed bound and the moment coordinates
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]
  {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d} {ε : ℝ}

namespace Direct

def clip (R : ℝ) (v : ι → ℝ) (i : ι) := max (-R) (min R (v i))

theorem clip_bound {R : ℝ} (hR : 0 ≤ R) (v : ι → ℝ) : ‖clip R v‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i => abs_le.mpr ⟨le_max_left _ _,?_⟩
  exact max_le (by linarith) (min_le_left _ _)

theorem clip_eq {R : ℝ} {v : ι → ℝ} (hv : ‖v‖ ≤ R) : clip R v = v := by
  funext i
  have hh : |v i| ≤ R := (norm_le_pi_norm v i).trans hv
  rw [clip,min_eq_right (abs_le.mp hh).2,max_eq_right (abs_le.mp hh).1]

theorem clip_lip (R : ℝ) : LipschitzWith 1 (clip (ι := ι) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  refine le_trans ?_ (norm_le_pi_norm (v-w) i)
  simp only [Pi.sub_apply,clip,Real.norm_eq_abs]
  generalize v i = a
  generalize w i = b
  simp only [max_def,min_def,abs_le]
  split_ifs <;> constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b),abs_nonneg (a-b)]

namespace Basis
variable (F : Basis P ι)

def testNorm := ‖fun i => ‖F.test i‖‖

theorem raw_bound {W : Window P ι} (hw : F.Fits W) (t : ℝ) (Q : ProbabilityMeasure ℝ)
    (v : ι → ℝ) (i : ι) : ‖(W.family t).raw Q v i‖ ≤ F.testNorm := by
  have he : (W.family t).test = F.test := hw.1
  apply ((W.family t).raw_bound Q v i).trans
  rw [he]
  exact (le_abs_self _).trans (norm_le_pi_norm (fun j => ‖F.test j‖) i)

theorem projection_bound {W : Window P ι} (hw : F.Fits W) (t : ℝ) (Q : ProbabilityMeasure ℝ)
    (hε : 0 < ε) {m : ι → ℝ} {R : ℝ} (hm : ‖m‖ ≤ R) :
    ‖(W.family t).project Q ε m‖ ≤ (R+F.testNorm)/ε := by
  have hr := (norm_nonneg _).trans hm
  have hn : 0 ≤ F.testNorm := norm_nonneg _
  let v := (W.family t).project Q ε m
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have he : (W.family t).raw Q v i + ε * v i = m i :=
    congrFun ((W.family t).project_spec Q hε m) i
  apply (le_div_iff₀' hε).mpr
  change ε * ‖v i‖ ≤ _
  rw [← Real.norm_of_nonneg hε.le,← norm_mul,show ε * v i = m i - _ from eq_sub_of_add_eq' he]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm _ _).trans hm)
    (F.raw_bound hw t Q v i))

include F in
theorem speed_bound (B : Bounds P D) (A : Target d) (Q : ℝ → ProbabilityMeasure ℝ)
    (φ : ι → PlaneTest d) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Window P ι, F.Fits W → ∀ t v, ‖v‖ ≤ M →
      ‖W.planeRhs Q φ t v‖ ≤ C := by
  obtain ⟨N,hN,h⟩ := F.bounded_R M
  let c (i : ι) := (φ i).size B A * (N+1)
  refine ⟨‖fun i => c i + c i + c i‖,norm_nonneg _,?_⟩
  intro W hw t v hv
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have hh (j : FluxKind) : ‖W.fieldCol Q j (φ i) t v‖ ≤ c i := by
    have hu (x : ℝ) : ‖W.pairCol j (φ i) t v x‖ ≤ c i :=
      (norm_integral_le_integral_norm _).trans
        (((((W.family t).fibre v x).column_control B A (φ i) x j).2).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left (h W hw t v hv x) _) ((φ i).size_nonneg B A)))
    have he := norm_integral_le_of_norm_le_const (μ := (Q t : Measure ℝ)) (ae_of_all _ hu)
    simpa only [Window.fieldCol,probReal_univ,mul_one] using he
  rw [(W.plane_generator Q B A φ t v i).2]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (hh .physical) (hh .calibrated))) (hh .mixed)).trans
      ((le_abs_self _).trans (norm_le_pi_norm (fun j => c j + c j + c j) i)))

end Basis
end Direct

namespace Window
variable (W : Window P ι) (Z : ScalarRealization A μ) (φ : ι → PlaneTest d)

def invPath (ε : ℝ) (m : ℝ → ι → ℝ) (t : ℝ) := (W.family t).project (Z.Q t) ε (m t)

def momentField (ε t : ℝ) (m : ι → ℝ) :=
  W.planeRhs Z.Q φ t ((W.family t).project (Z.Q t) ε m)

theorem invPath_continuous (hε : 0 < ε) {m : ℝ → ι → ℝ} (hm : Continuous m) :
    Continuous (W.invPath Z ε m) := by
  let X (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) := z (scalarTimeClamp d.T d.T_pos.le t)
  have hX : Measurable (Function.uncurry X) := by unfold Function.uncurry X; fun_prop
  exact continuous_projection W.family Z.Q hε
    (W.continuous_raw (Z.ν : Measure _) Z.Q X (fun t => hX.comp (measurable_const.prodMk measurable_id))
      (fun z => z.continuous.comp (scalarTimeClamp _ _).continuous) (fun _ => rfl)) hm

theorem field_measurable_path (B : Bounds P D) (hε : 0 < ε)
    {m : ℝ → ι → ℝ} (hm : Continuous m) :
    Measurable (fun t => W.momentField Z φ ε t (m t)) := by
  let X (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) := z (scalarTimeClamp d.T d.T_pos.le t)
  have hX : Measurable (Function.uncurry X) := by unfold Function.uncurry X; fun_prop
  refine Measurable.of_eval fun i => ?_
  have h (j : FluxKind) := W.fieldCol_measurable Z.Q (Z.ν : Measure _) X hX
    (fun _ => rfl) j (φ i) (W.invPath_continuous Z hε hm)
  change Measurable (fun t => W.planeRhs Z.Q φ t (W.invPath Z ε m t) i)
  simp_rw [fun t => (W.plane_generator Z.Q B A φ t (W.invPath Z ε m t) i).2]
  exact ((h .physical).add (h .calibrated)).add (h .mixed)

theorem field_lip_clip (B : Bounds P D) (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t v w, ‖W.momentField Z φ ε t (Direct.clip R v) -
      W.momentField Z φ ε t (Direct.clip R w)‖ ≤ K * ‖v-w‖ := by
  let F : Direct.Basis P ι := ⟨W.test,W.L,W.hL⟩
  let M := (R+F.testNorm)/ε
  choose c hc h using fun i => W.fieldCol_lip Z.Q B A (φ i) M
  let k := Real.sqrt (Fintype.card ι : ℝ) / ε
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨3 * ‖c‖ * k,by positivity,?_⟩
  intro t v w
  let u := fun z => (W.family t).project (Z.Q t) ε (Direct.clip R z)
  have hu (z) : ‖u z‖ ≤ M := F.projection_bound ⟨rfl,rfl⟩ t _ hε (Direct.clip_bound hR z)
  have hj : ‖u v - u w‖ ≤ k * ‖v-w‖ := by
    have hh := (((W.family t).project_lipschitz (Z.Q t) hε).comp (Direct.clip_lip R)).dist_le_mul v w
    change dist (u v) (u w) ≤ k * 1 * dist v w at hh
    rw [mul_one,dist_eq_norm,dist_eq_norm] at hh
    exact hh
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have he (j : FluxKind) : ‖W.fieldCol Z.Q j (φ i) t (u v) - W.fieldCol Z.Q j (φ i) t (u w)‖ ≤
      ‖c‖ * (k * ‖v-w‖) := (h i j t _ _ (hu v) (hu w)).trans
    (mul_le_mul ((le_abs_self _).trans (norm_le_pi_norm c i)) hj (norm_nonneg _) (norm_nonneg _))
  change ‖W.planeRhs Z.Q φ t (u v) i - W.planeRhs Z.Q φ t (u w) i‖ ≤ _
  rw [(W.plane_generator Z.Q B A φ t (u v) i).2,(W.plane_generator Z.Q B A φ t (u w) i).2,
    add_sub_add_comm,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (he .physical) (he .calibrated))) (he .mixed)).trans_eq
      (by ring))

end Window

end
end LSV.Interval
