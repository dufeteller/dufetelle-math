/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.WindowDomination
import LSV.Interval.FiniteDensity

/-!
# Integrability of the confinement term at each rank

The only lower bound needed here is for the exponential partition. It
comes from the parameter-zero law. Its value may depend on the rank.
No lower bound on the market density is used.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]
  {Q : ℝ → ProbabilityMeasure ℝ}

theorem PriceDensity.integrable_base (q : PriceDensity d.T Q) : Integrable q.q d.base := by
  rw [d.base_eq]
  refine (integrable_prod_iff q.measurable.aestronglyMeasurable).mpr
    ⟨d.ae_clock.mono (fun _ ht => q.integrable _ ht),?_⟩
  apply (integrable_const (1 : ℝ)).congr
  filter_upwards [d.ae_clock] with t ht
  simp only [Real.norm_of_nonneg (q.positive t ht _).le,q.mass t ht]

namespace Window
variable (W : Window P ι)

theorem lower_partition {M : ℝ} (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc W.τ d.T, ∀ v : ι → ℝ, ‖v‖ ≤ M → ∀ x,
      c ≤ (W.atParam (s,v,x)).Z := by
  have hc : Continuous (fun t => (W.atParam (t,0,0)).Z) :=
    W.partition_continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨u,_,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr W.hτ.2) hc.continuousOn
  refine ⟨exp (-W.radius M) * (W.atParam (u,0,0)).Z,
    mul_pos (exp_pos _) (W.atParam _).Z_pos,fun s hs v hv x => ?_⟩
  refine (mul_le_mul_of_nonneg_left (hmin hs) (exp_pos _).le).trans ?_
  let f := W.atParam (s,0,0)
  let g := W.atParam (s,v,x)
  change exp (-W.radius M) * f.Z ≤ g.Z
  unfold Fibre.Z
  rw [← integral_const_mul]
  apply integral_mono (f.integrable_exp.const_mul _) g.integrable_exp
  intro y
  dsimp only
  rw [← exp_add,exp_le_exp]
  have hz : -W.radius M ≤ g.z y :=
    (abs_le.mp (((W.family s).z_bound hv x y).trans (W.bound_le s hM))).1
  have he : f.z y = 0 := by simp [f,atParam,Family.fibre,Family.z]
  change -W.radius M + (f.z y - g.a*P.U (g.t,y)) ≤ g.z y - g.a*P.U (g.t,y)
  rw [he]
  linarith

theorem weighted_majorant {θ : ℝ → ι → ℝ} (hc : Continuous θ) :
    ∃ G : ℝ → ℝ, Integrable G d.factor ∧
      ∀ s ∈ Icc W.τ d.T, ∀ x, ∀ y ∈ d.I, (W.state θ (s,x)).u y * P.R (s,y) ≤ G y := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := W.τ) (b := d.T)).exists_bound_of_continuousOn
    hc.continuousOn
  have hM' := (norm_nonneg _).trans (hM _ (left_mem_Icc.mpr W.hτ.2))
  obtain ⟨c,hc',h⟩ := W.lower_partition hM'
  obtain ⟨G,hi,hG⟩ := W.uniform_majorant M
  refine ⟨fun y => G y / c,hi.div_const _,fun s hs x y hy => ?_⟩
  let f := W.state θ (s,x)
  have ht : s ∈ Icc 0 d.T := ⟨W.hτ.1.le.trans hs.1,hs.2⟩
  have hlo : c ≤ f.Z := h s hs _ (hM _ hs) x
  have hg : P.R (s,y) ≤ W.growth s y := by
    unfold growth
    rw [W.time_eq hs]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hb : exp (f.exponent y) * P.R (s,y) ≤ G y :=
    (mul_le_mul_of_nonneg_left hg (exp_pos _).le).trans (hG (s,θ s,x) (hM s hs) y hy)
  rw [Fibre.u,div_mul_eq_mul_div]
  exact div_le_div₀ ((mul_pos (exp_pos _) (P.R_pos ht hy)).le.trans hb) hb hc' hlo

theorem weighted_integrable (q : PriceDensity d.T Q) {θ : ℝ → ι → ℝ} (hc : Continuous θ) :
    Integrable (fun z => weightR P z * W.joint q θ z) d.cylinder := by
  obtain ⟨G,hi,h⟩ := W.weighted_majorant hc
  have hm : Measurable (weightR P) :=
    P.mR.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  apply (q.integrable_base.abs.mul_prod hi.abs).mono'
    (hm.mul (W.joint_measurable q θ hc)).aestronglyMeasurable
  filter_upwards [d.ae_domain] with z hz
  change ‖P.R (z.1.1,z.2) * W.joint q θ z‖ ≤ |q.q z.1| * |G z.2|
  have hR : 0 < P.R (z.1.1,z.2) := P.R_pos hz.1 hz.2
  rw [Real.norm_of_nonneg (mul_nonneg hR.le (W.joint_nonneg q θ z))]
  by_cases ht : z.1.1 ∈ Icc W.τ d.T
  · have hb := h _ ht z.1.2 _ hz.2
    simp only [joint,ht,ite_true]
    rw [mul_left_comm,mul_comm (P.R _)]
    exact mul_le_mul (le_abs_self _) (hb.trans (le_abs_self _))
      (mul_pos ((W.state θ z.1).u_pos _) (P.R_pos hz.1 hz.2)).le (abs_nonneg _)
  · simp only [joint,ht,ite_false,mul_zero]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

end Window
end
end LSV.Interval
