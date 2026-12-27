/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.LocalScore

/-!
# Averaging a backward cover, including the terminal time
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}


def centers (R r : ℝ) := Icc (R^2) (2*R^2+r^2) ×ˢ (univ : Set ℝ)
def anchor (R : ℝ) (z : Pt) : Pt := (min z.1 (2*R^2),z.2)

variable {r R : ℝ} {w : Pt} {F : Pt → ℝ≥0∞}

theorem surrounds (hw : w ∈ band R ×ˢ (univ : Set ℝ)) (_hr : 0 < r) :
    let S := rect (w.1+r^2,w.2) r
    S ⊆ centers R r ∧ ∀ z ∈ S, w ∈ rect (anchor R z) r := by
  intro S
  constructor
  · intro z hz
    refine ⟨⟨?_,?_⟩,mem_univ _⟩ <;>
      linarith [hz.1.1,hz.1.2,hw.1.1,hw.1.2]
  intro z hz
  have hh : w.1 ≤ min z.1 (2*R^2) := le_min (by simpa using hz.1.1) hw.1.2
  have h₀ : min z.1 (2*R^2) ≤ z.1 := min_le_left _ _
  simp only [anchor,rect,mem_prod,mem_Icc]
  exact ⟨⟨by linarith [hz.1.2],hh⟩,by linarith [hz.2.2],by linarith [hz.2.1]⟩

theorem moving_cover (R : ℝ) (hr : 0 < r) (hf : Measurable F) :
    ENNReal.ofReal (2*r^3) * (∫⁻ w in band R ×ˢ univ, F w) ≤
      ∫⁻ z in centers R r, ∫⁻ w in rect (anchor R z) r, F w := by
  let G (w z : Pt) := (rect (anchor R z) r).indicator F w
  have hm : Measurable (Function.uncurry G) := by
    let S : Set (Pt × Pt) := {u | u.1 ∈ rect (anchor R u.2) r}
    have hs : MeasurableSet S := by
      have ha : Continuous (fun u : Pt × Pt => anchor R u.2) := by unfold anchor; fun_prop
      exact ((isClosed_le (ha.fst.sub continuous_const) continuous_fst.fst).inter
        (isClosed_le continuous_fst.fst ha.fst)).measurableSet.inter
          (((isClosed_le (ha.snd.sub continuous_const) continuous_fst.snd).inter
            (isClosed_le continuous_fst.snd (ha.snd.add continuous_const))).measurableSet)
    exact (hf.comp measurable_fst).indicator hs
  rw [← lintegral_const_mul _ hf]
  have hh : ∀ w ∈ band R ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (2*r^3) * F w ≤ ∫⁻ z in centers R r, G w z := by
    intro w hw
    obtain ⟨hs,he⟩ := surrounds hw hr
    let S := rect (w.1+r^2,w.2) r
    have hv : volume S = ENNReal.ofReal (2*r^3) := by
      rw [← rect_measure (w.1+r^2,w.2) hr,Measure.real,ENNReal.ofReal_toReal
        (rect_compact _ _).measure_lt_top.ne]
    rw [← hv,mul_comm,← setLIntegral_const]
    apply le_trans _ (lintegral_mono_set hs)
    refine lintegral_mono_ae ((ae_restrict_mem (rect_compact _ _).measurableSet).mono fun z hz => ?_)
    exact (indicator_of_mem (he z hz) F).symm.le
  refine (lintegral_mono_ae ((ae_restrict_mem
    (measurableSet_Icc.prod MeasurableSet.univ)).mono hh)).trans ?_
  refine (lintegral_mono_set (subset_univ _)).trans ?_
  rw [Measure.restrict_univ,lintegral_lintegral_swap (f := G) hm.aemeasurable]
  refine le_of_eq (lintegral_congr_ae (ae_of_all _ fun z => ?_))
  exact lintegral_indicator (rect_compact _ _).measurableSet _

variable {c C γ : ℝ}

def bellMass (c C γ : ℝ) := (2*C*exp c)^γ * √(π/(γ*(c/4)))

theorem bell_lintegral (hc : 0 < c) (hC : 0 < C) (hγ : 0 < γ) (hR : 0 < R) (x : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal ((bell c C R x y)^γ)) =
      ENNReal.ofReal (bellMass c C γ * R) := by
  let b := γ*(c/4)
  have hb : 0 < b := by unfold b; positivity
  let F (y : ℝ) := exp (-b * (y^2))
  let D := (2*C*exp c)^γ
  have he (y : ℝ) : (bell c C R x y)^γ = D * F ((y-x)/R) := by
    unfold bell D F b
    rw [Real.mul_rpow (by positivity) (by positivity),← exp_mul]
    congr 2
    ring
  have hi : Integrable F := integrable_exp_neg_mul_sq hb
  have hi' : Integrable (fun y => F (y/R)) := by
    simpa only [div_eq_mul_inv] using hi.comp_mul_right' (inv_ne_zero hR.ne')
  have hp : 0 < D := by unfold D; positivity
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal ((hi'.comp_sub_right x).const_mul D)
    (ae_of_all _ fun _ => mul_nonneg hp.le (exp_pos _).le),integral_const_mul,
    integral_sub_right_eq_self (fun y => F (y/R)) x,Measure.integral_comp_div,abs_of_pos hR,
    smul_eq_mul,show (∫ y, F y) = √(π/b) from integral_gaussian b]
  congr 1
  unfold D bellMass b
  ring

theorem cover_bound {D d p : ℝ} (hc : 0 < c) (hC : 0 < C) (hγ : 0 < γ)
    (hd : 0 < d) (hR : 0 < R) (hD : 0 < D) (x : ℝ) (hf : Measurable F)
    (hh : ∀ z : Pt, z.1 ∈ band R → (∫⁻ w in rect z (d*R/4), F w) ≤
      ENNReal.ofReal (D*(R^2/R^p)*(bell c C R x z.2)^γ)) :
    (∫⁻ w in band R ×ˢ univ, F w) ≤
      ENNReal.ofReal ((D*bellMass c C γ*(1+(d/4)^2)/(2*(d/4)^3))*(R^2/R^p)) := by
  let r := d*R/4
  have hr : 0 < r := by unfold r; positivity
  let I := Icc (R^2) (2*R^2+r^2)
  let f (z : Pt) := ENNReal.ofReal (D*(R^2/R^p)*(bell c C R x z.2)^γ)
  have hm : Measurable f := by unfold f bell; fun_prop
  have hu : (∫⁻ z in centers R r, ∫⁻ w in rect (anchor R z) r, F w) ≤
      ∫⁻ z in centers R r, f z := by
    refine lintegral_mono_ae (((ae_restrict_mem
      (measurableSet_Icc.prod MeasurableSet.univ)).mono fun z hz => ?_))
    exact hh (anchor R z) ⟨le_min hz.1.1 (by nlinarith),min_le_right _ _⟩
  have he := (moving_cover R hr hf).trans hu
  have hv : (∫⁻ z in centers R r, f z) =
      ENNReal.ofReal (D*(R^2/R^p)*(bellMass c C γ * R)*(R^2+r^2)) := by
    have hg : Measurable (fun y => ENNReal.ofReal ((bell c C R x y)^γ)) := by unfold bell; fun_prop
    erw [setLIntegral_prod f hm.aemeasurable]
    have hn (t : ℝ) : (∫⁻ y, f (t,y)) =
        ENNReal.ofReal (D*(R^2/R^p)*(bellMass c C γ * R)) := by
      unfold f
      simp only [ENNReal.ofReal_mul (show 0 ≤ D*(R^2/R^p) by positivity)]
      rw [lintegral_const_mul _ hg,bell_lintegral hc hC hγ hR]
    simp only [Measure.restrict_univ,hn]
    rw [setLIntegral_const,Real.volume_Icc,show 2*R^2+r^2-R^2 = R^2+r^2 by ring,
      ← ENNReal.ofReal_mul (by unfold bellMass; positivity)]
  rw [hv] at he
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < 2*r^3)).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r^3)]
  refine he.trans_eq ?_
  congr 1
  unfold r
  field_simp

end
end LSV.Calibration.V5
