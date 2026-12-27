/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FibreBudget
import LSV.Interval.PriceSource
import LSV.Interval.UniformBudget

/-!
# Uniform joint control of the singular price remainder

This estimate holds at every live time, without the rate inequality.
Its constant is fixed before the scalar realization, the potential
weight, the tests and the rank. It applies also to point starts.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {ι : Type*} [Fintype ι]
  {Q : ℝ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {φ : ℕ → InteriorTest d} {L : ℝ}

namespace Window
variable (W : Window P ι)

def source (q : PriceDensity d.T Q) (θ : ℝ → ι → ℝ) (t : ℝ) (z : ℝ × ℝ) :=
  d.source t z.1 (q.score (t,z.1)) (W.state θ (t,z.1)).law z.2

theorem source_measurable (q : PriceDensity d.T Q) {θ : ℝ → ι → ℝ} (hc : Continuous θ)
    {t : ℝ} (ht : t ∈ Icc W.τ d.T) : Measurable (W.source q θ t) := by
  have hm : Measurable (fun x => d.mean t x (W.state θ (t,x)).law) := by
    have h := (W.mean_measurable hc).comp (measurable_const (a := t) |>.prodMk measurable_id)
    simp only [Function.comp_def,W.time_eq ht,id_eq] at h
    exact h
  have hs : Measurable (fun z : ℝ × ℝ => q.score (t,z.1)) :=
    q.score_measurable.comp (measurable_const.prodMk measurable_fst)
  have hv : Measurable (fun z : ℝ × ℝ => d.V (t,z)) :=
    d.mV.comp (measurable_const.prodMk measurable_id)
  exact (measurable_const.mul (measurable_const.add (hs.pow_const (2 : ℕ)))).mul
    (hv.div (hm.comp measurable_fst)).inv

theorem source_nonnegative (B : Bounds P D) (q : PriceDensity d.T Q) (θ : ℝ → ι → ℝ)
    {t : ℝ} (ht : t ∈ Icc W.τ d.T) (x y : ℝ) (hy : y ∈ d.I) :
    0 ≤ W.source q θ t (x,y) := by
  have hm := ((W.state θ (t,x)).calibrated B x).2.1
  have he : (W.state θ (t,x)).t = t := W.time_eq ht
  rw [he] at hm
  have hv := d.V_pos t ⟨W.hτ.1.le.trans ht.1,ht.2⟩ x y hy
  exact mul_nonneg (by positivity) (inv_nonneg.mpr (div_pos hv hm).le)

end Window

theorem Approximation.costR_eq (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) :
    (∫ x, (S.W n).costR (S.θ n) t x ∂(Q t : Measure ℝ)) = S.confinement q n t := by
  rw [← q.law t ((S.W n).live ht),
    integral_withDensity_ofReal _ _ (q.continuous _ ((S.W n).live ht)).measurable.aemeasurable
      (ae_of_all _ fun x => (q.positive _ ((S.W n).live ht) x).le)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he := (S.W n).fibre_average q (S.θ n) ht (fun z => P.R (t,z.2)) x
  exact he.symm.trans (integral_congr_ae (ae_of_all _ fun y =>
    mul_comm (S.density q n ((t,x),y)) (P.R (t,y))))


theorem Bounds.joint_source (B : Bounds P D) (A : Target d) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ProbabilityMeasure (ℝ × ℝ), ∀ Z : ScalarRealization A μ,
      ∀ φ : ℕ → InteriorTest d, ∀ L : ℝ, ∀ S : Approximation P μ Z.Q φ L,
      ∀ n, ∀ t ∈ Icc (S.W n).τ d.T,
      Integrable (fun z => Model.slice (S.density Z.density n) t z *
        (S.W n).source Z.density (S.θ n) t z) d.plane ∧
      (∫ z, Model.slice (S.density Z.density n) t z * (S.W n).source Z.density (S.θ n) t z
        ∂d.plane) ≤ C * S.confinement Z.density n t := by
  let s := Real.conjExponent B.h
  have hh : B.h.HolderConjugate s := Real.HolderConjugate.conjExponent B.one_lt
  have hs : 1 < 2*s := by linarith [hh.symm.lt]
  obtain ⟨K,hK,h⟩ := B.fibre_source hh
  obtain ⟨C,hC,hc⟩ := A.weighted_scores hs
  have hT := d.T_pos
  refine ⟨K + (d.T^(2*s) + C),by positivity,fun μ Z φ L S n t ht => ?_⟩
  let W := S.W n
  let g := W.source Z.density (S.θ n) t
  let a := fun x => d.T^(2*s) + |t * Z.density.score (t,x)|^(2*s)
  have ht' : t ∈ Icc 0 d.T := ⟨W.hτ.1.le.trans ht.1,ht.2⟩
  obtain ⟨hi,hb⟩ := hc μ Z t (W.live ht)
  have ha : Integrable a (Z.Q t : Measure ℝ) := (integrable_const _).add hi
  have hu (x : ℝ) :
      Integrable (fun y => g (x,y)) (W.state (S.θ n) (t,x)).law ∧
      W.conditional (S.θ n) t g x ≤ K * W.costR (S.θ n) t x + a x := by
    let f := W.state (S.θ n) (t,x)
    have he : f.t = t := W.time_eq ht
    have hr := f.integrable_R
    rw [he] at hr
    exact h t ht' x (Z.density.score (t,x)) f.law inferInstance f.supported hr
  obtain ⟨hj,he⟩ := W.transfer (S.continuous n) ht Z.density
    (W.source_measurable Z.density (S.continuous n) ht)
    (W.source_nonnegative B Z.density _ ht) (fun x => (hu x).1) ha
    (k := K) (fun x => (hu x).2)
  have hl : 1 ≤ S.confinement Z.density n t := by
    rw [← S.costR_eq Z.density n ht]
    have h' := integral_mono (integrable_const 1)
      (W.costR_integrable (S.continuous n) ht (Z.Q t)) (W.costR_lower ht (S.θ n))
    rwa [integral_const,probReal_univ,one_smul] at h'
  refine ⟨hj,he.trans ?_⟩
  rw [S.costR_eq Z.density n ht,add_mul]
  apply add_le_add_right
  unfold a
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  exact (add_le_add_right hb _).trans (le_mul_of_one_le_right (by positivity) hl)

end
end LSV.Interval
