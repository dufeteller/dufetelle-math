/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.JointIntegrals
import LSV.Interval.DualEnergy

/-!
# A rank-independent lower bound on the actual joint energy

No entropy or first moment of the log price is required. In particular
the sign of the entropy is not used to discard it. Its negative part
costs half of the potential bound and one Gaussian integral.
-/

open MeasureTheory Set Real
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]

def offset (P : Potential d) (L : ℝ) :=
  d.T^2 * ∫ y : ℝ, exp (-(L / (2*d.T^2)*P.c) * y^2)

namespace Window

variable (W : Window P ι) (θ : ℝ → ι → ℝ)

def meanCost (t x : ℝ) := (W.state θ (t,x)).cost

theorem meanCost_measurable (hc : Continuous θ) (t : ℝ) : Measurable (W.meanCost θ t) := by
  have hm : Measurable (fun z : ℝ × ℝ => (W.state θ (t,z.1)).u z.2 * P.U (W.time t,z.2)) :=
    ((W.u_measurable hc).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul
      (P.mU.comp (measurable_const.prodMk measurable_snd))
  change Measurable (fun x => (W.state θ (t,x)).cost)
  simp only [Fibre.cost,Fibre.average]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := d.factor)).measurable

theorem pointwise_lower (t x : ℝ) :
    W.L / 2 * W.meanCost θ t x ≤
      (W.family t).free (θ t) x + offset P W.L :=
  sub_le_iff_le_add.mp ((W.state θ (t,x)).coercive W.hL)

theorem meanCost_integrable (hc : Continuous θ) (t : ℝ) (ν : ProbabilityMeasure ℝ) :
    Integrable (W.meanCost θ t) (ν : Measure ℝ) := by
  have hi := ((W.family t).free_integrable ν (θ t)).add
    (integrable_const (μ := (ν : Measure ℝ)) (offset P W.L))
  refine (hi.div_const (W.L / 2)).mono'
    (W.meanCost_measurable θ hc t).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ W.meanCost θ t x from (W.state θ (t,x)).cost_nonneg)]
  exact (le_div_iff₀' (half_pos W.hL)).mpr (W.pointwise_lower θ t x)

theorem lower (hc : Continuous θ) (t ε : ℝ) (ν : ProbabilityMeasure ℝ) :
    W.L / 2 * (∫ x, W.meanCost θ t x ∂(ν : Measure ℝ)) +
        ε / 2 * ∑ i, (θ t i)^2 ≤
      (W.family t).energy ν ε (θ t) + offset P W.L := by
  have hi := (W.family t).free_integrable ν (θ t)
  have hcst : Integrable (fun _ => offset P W.L) (ν : Measure ℝ) := integrable_const _
  have h := integral_mono ((W.meanCost_integrable θ hc t ν).const_mul (W.L/2))
    (hi.add hcst) (W.pointwise_lower θ t)
  simp only [Pi.add_apply,integral_const_mul] at h
  rw [integral_add hi hcst,integral_const,probReal_univ,one_smul] at h
  unfold Family.energy
  linarith

variable {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity d.T Q)

theorem joint_lower (hc : Continuous θ) {t : ℝ} (ht : t ∈ Icc W.τ d.T) (ε : ℝ) :
    Integrable (fun z => Model.slice (W.joint q θ) t z * P.U (t,z.2)) d.plane ∧
    W.L / 2 * (∫ z, Model.slice (W.joint q θ) t z * P.U (t,z.2) ∂d.plane) +
        ε / 2 * ∑ i, (θ t i)^2 ≤
      (W.family t).energy (Q t) ε (θ t) + offset P W.L := by
  let g := fun z : ℝ × ℝ => P.U (t,z.2)
  have he (x : ℝ) : (fun y => g (x,y)) = fun y =>
      P.U ((W.state θ (t,x)).t,y) := by
    change (fun y => P.U (t,y)) = fun y => P.U (W.time t,y)
    rw [W.time_eq ht]
  have hid : (fun x => ∫ y, g (x,y) ∂(W.state θ (t,x)).law) = W.meanCost θ t := by
    funext x
    rw [he x]
    rfl
  have hi : Integrable (fun z => Model.slice (W.joint q θ) t z * g z) d.plane := by
    refine W.joint_integrable_of_nonneg q θ ht hc g
      (P.mU.comp (measurable_const.prodMk measurable_snd))
      (fun _ _ hy => (P.pos ⟨(W.live ht).1.le,ht.2⟩ hy).le) ?_ ?_
    · intro x
      rw [he x]
      exact (W.state θ (t,x)).integrable_U
    · rw [hid]
      exact W.meanCost_integrable θ hc t _
  refine ⟨hi,?_⟩
  have hh := W.joint_average q θ ht g hi
  rw [hid] at hh
  exact (show W.L / 2 * (∫ z, Model.slice (W.joint q θ) t z * g z ∂d.plane) +
      ε / 2 * ∑ i, (θ t i)^2 ≤ _ from by rw [hh]; exact W.lower θ hc t ε (Q t))

end Window
end
end LSV.Interval
