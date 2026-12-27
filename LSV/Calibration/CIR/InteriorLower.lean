/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorKernel

/-!
# Lower bound of a neighborhood test after spatial averaging
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open ProbabilityTheory
variable {n : ℕ} {p z : Cell} {C O : Set Point} {δ : ℝ}


def inside (R : ℝ) (p : Cell) :=
  ∀ z, dist p z < 1 → z ∈ Icc (-R) R ×ˢ Icc (-R) R

theorem inside_of_le (h : |p.1|+1 ≤ R) (k : |p.2|+1 ≤ R) : inside R p := by
  intro z hz
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at hz
  have he {x y : ℝ} (hh : |x|+1 ≤ R) (hy : |x-y| < 1) : y ∈ Icc (-R) R := by
    obtain ⟨hl,hr⟩ := abs_lt.mp hy
    constructor <;> linarith [le_abs_self x,neg_le_abs x]
  exact ⟨he h hz.1,he k hz.2⟩

def restricted (O : Set Point) (t : ℝ) (n : ℕ) (p z : Cell) :=
  O.indicator (fun w => product n p w.2) (t,z)

theorem covers (hO : Metric.cthickening δ C ⊆ O) (hn : (entropyScalarBump n).rOut < δ)
    (hp : (t,p) ∈ C) (hR : inside R p) :
    (∫ z, restricted O t n p z ∂region R) = 1 := by
  have he (z : Cell) (h : product n p z ≠ 0) : (t,z) ∈ O := by
    apply hO
    refine Metric.mem_cthickening_of_dist_le _ (t,p) _ _ hp ?_
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_comm]
    exact ((product_close h).trans hn).le
  have hh : restricted O t n p = product n p := by
    funext z
    by_cases hz : (t,z) ∈ O
    · exact indicator_of_mem hz _
    simp [restricted,hz,show product n p z = 0 from by_contra (fun h => hz (he z h))]
  rw [hh,region,space,Measure.prod_restrict,
    setIntegral_eq_integral_of_forall_compl_eq_zero _ (s := Icc (-R) R ×ˢ Icc (-R) R)]
  · exact product_mass n p
  intro z hz
  exact by_contra (fun h => hz (hR z ((product_close h).trans_le (radius n))))

variable {m : Measure Cell} {w : Cell → ℝ} {a : Cell → Cell}

theorem testing_below (hC : MeasurableSet C) (hm : MeasurableSet O)
    (hO : Metric.cthickening δ C ⊆ O) (hn : (entropyScalarBump n).rOut < δ)
    (ha : Measurable a) (hw : Integrable w m) (hp : ∀ᵐ b ∂m, 0 ≤ w b)
    (hR : ∀ᵐ b ∂m, w b ≠ 0 → inside R (a b)) [IsFiniteMeasure m] :
    (∫ b, C.indicator (fun _ => (1:ℝ)) (t,a b) * w b ∂m) ≤
      ∫ z, O.indicator (fun p => ∫ b, w b*product n (a b) p.2 ∂m) (t,z) ∂region R := by
  obtain ⟨B,_,hB⟩ := product_bound n
  let g (b z : Cell) := w b*restricted O t n (a b) z
  have hg : Integrable (Function.uncurry g) (m.prod (region R)) := by
    have hk : Measurable (fun z : Cell × Cell => product n (a z.1) z.2) :=
      (product_cont n).measurable.comp ((ha.comp measurable_fst).prodMk measurable_snd)
    have h₀ : Measurable (fun z : Cell × Cell => restricted O t n (a z.1) z.2) := by
      convert hk.indicator ((measurable_const (a := t) |>.prodMk measurable_snd) hm) using 1
      funext z
      by_cases h : (t,z.2) ∈ O <;> simp [restricted,indicator,h]
    refine (hw.comp_fst (region R)).mul_bdd h₀.aestronglyMeasurable (c := |B|) (ae_of_all _ fun z => ?_)
    by_cases h : (t,z.2) ∈ O
    · simpa only [restricted,indicator_of_mem h] using! (hB (a z.1) z.2).trans (le_abs_self _)
    simp [restricted,h]
  have h₁ : Integrable (fun b => C.indicator (fun _ => (1:ℝ)) (t,a b)*w b) m := by
    refine hw.bdd_mul ((measurable_const.indicator hC).comp
      (measurable_const.prodMk ha)).aestronglyMeasurable (c := 1) (ae_of_all _ fun b => ?_)
    by_cases h : (t,a b) ∈ C <;> simp [indicator,h]
  refine le_trans (b := ∫ p, Function.uncurry g p ∂m.prod (region R)) ?_ ?_
  · rw [integral_prod _ hg]
    refine integral_mono_ae h₁ hg.integral_prod_left ?_
    filter_upwards [hp,hR] with b hb hr
    simp only [Function.uncurry,g,integral_const_mul]
    by_cases h : w b = 0
    · simp [h]
    by_cases hc : (t,a b) ∈ C
    · rw [indicator_of_mem hc,covers hO hn hc (hr h),one_mul,mul_one]
    rw [indicator_of_notMem hc,zero_mul]
    exact mul_nonneg hb (integral_nonneg (fun z => indicator_nonneg
      (fun _ _ => product_nonneg _ _ _) _))
  rw [integral_prod_symm _ hg]
  refine le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))
  by_cases h : (t,z) ∈ O <;> simp [Function.uncurry,g,restricted,h]

end InteriorDensity


end
end LSV.Calibration.CIR
