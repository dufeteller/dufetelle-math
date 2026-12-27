/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.WeightedDensity
import LSV.Interval.JointIntegrals

/-!
# Transfer of conditional estimates to the calibrated joint law

On each live time slice the mean of R is finite. A uniform conditional
inequality with a price-dependent remainder can therefore be integrated
without postulating any additional regularity of the kernel.
-/

open MeasureTheory Set Real
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]
  {Q : ℝ → ProbabilityMeasure ℝ}

namespace Window
variable (W : Window P ι) {θ : ℝ → ι → ℝ} (hc : Continuous θ)
  {t : ℝ} (ht : t ∈ Icc W.τ d.T)

def conditional (θ : ℝ → ι → ℝ) (t : ℝ) (g : ℝ × ℝ → ℝ) (x : ℝ) :=
  ∫ y, g (x,y) ∂(W.state θ (t,x)).law

def costR (θ : ℝ → ι → ℝ) (t : ℝ) :=
  W.conditional θ t (fun z => P.R (t,z.2))

include hc in
theorem conditional_measurable (t : ℝ) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable (W.conditional θ t g) := by
  have hm := ((W.u_measurable hc).comp
    ((measurable_const (a := t) |>.prodMk measurable_fst).prodMk measurable_snd)).mul hg
  unfold conditional
  simp_rw [Fibre.average]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := d.factor)).measurable

include ht in
theorem costR_lower (θ : ℝ → ι → ℝ) (x : ℝ) : 1 ≤ W.costR θ t x := by
  let f := W.state θ (t,x)
  have he : f.t = t := W.time_eq ht
  have hi := f.integrable_R
  rw [he] at hi
  have hh : ∀ᵐ y ∂f.law, 1 ≤ P.R (t,y) :=
    f.supported.mono fun _ hy => (P.one_le ⟨W.hτ.1.le.trans ht.1,ht.2⟩ hy).trans
      (P.upper t ⟨W.hτ.1.le.trans ht.1,ht.2⟩ _ hy)
  have h := integral_mono_ae (integrable_const _) hi hh
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

include hc ht in
theorem costR_integrable (ν : ProbabilityMeasure ℝ) :
    Integrable (W.costR θ t) (ν : Measure ℝ) := by
  obtain ⟨G,hi,hG⟩ := W.weighted_majorant hc
  have hm : Measurable (W.costR θ t) :=
    W.conditional_measurable hc t (P.mR.comp (measurable_const.prodMk measurable_snd))
  apply (integrable_const (∫ y, G y ∂d.factor)).mono' hm.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (zero_le_one.trans (W.costR_lower ht θ x))]
  let f := W.state θ (t,x)
  have he : f.t = t := W.time_eq ht
  have h := f.integrable_R
  rw [he] at h
  rw [costR,conditional,Fibre.average]
  exact integral_mono_ae (f.integrable_mul h) hi (d.ae_factor.mono fun _ hy => hG t ht x _ hy)

include hc ht in
theorem transfer (q : PriceDensity d.T Q) {g : ℝ × ℝ → ℝ}
    (hm : Measurable g) (hp : ∀ x, ∀ y ∈ d.I, 0 ≤ g (x,y))
    (hf : ∀ x, Integrable (fun y => g (x,y)) (W.state θ (t,x)).law)
    {k : ℝ} {a : ℝ → ℝ} (hi : Integrable a (Q t : Measure ℝ))
    (hb : ∀ x, W.conditional θ t g x ≤ k * W.costR θ t x + a x) :
    Integrable (fun z => Model.slice (W.joint q θ) t z * g z) d.plane ∧
      (∫ z, Model.slice (W.joint q θ) t z * g z ∂d.plane) ≤
        k * (∫ x, W.costR θ t x ∂(Q t : Measure ℝ)) + (∫ x, a x ∂(Q t : Measure ℝ)) := by
  have hR := W.costR_integrable hc ht (Q t)
  have h := (hR.const_mul k).add hi
  have hu : Integrable (W.conditional θ t g) (Q t : Measure ℝ) := by
    refine h.mono' (W.conditional_measurable hc t hm).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hh : 0 ≤ W.conditional θ t g x := integral_nonneg_of_ae
      ((W.state θ (t,x)).supported.mono fun _ hy => hp x _ hy)
    exact (Real.norm_of_nonneg hh).trans_le (hb x)
  have hj := W.joint_integrable_of_nonneg q θ ht hc g hm hp hf hu
  refine ⟨hj,?_⟩
  rw [W.joint_average q θ ht g hj,← integral_const_mul,← integral_add (hR.const_mul k) hi]
  exact integral_mono hu h hb

end Window
end
end LSV.Interval
