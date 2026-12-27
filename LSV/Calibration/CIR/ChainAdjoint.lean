/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainTime

/-!
# Space-time pairing with the adjoint spatial convolution
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}


variable {k : ℝ → ℝ}

theorem duality (hk : Measurable k) (ki : Integrable k)
    (hu : Measurable u) (hi : Integrable u) (hv : Measurable v) (hb : ∀ x, |v x| ≤ L) :
    Integrable (fun y => v y*sample k u y) ∧
    (∫ y, ‖v y*sample k u y‖) ≤ L*(∫ z, ‖k z‖)*(∫ x, ‖u x‖) ∧
    (∫ y, v y*sample k u y) = (∫ x, spread k v x*u x) := by
  let G := fun z : ℝ × ℝ => k (z.1-z.2)*u z.1
  have hm : Measurable G :=
    (hk.comp (measurable_fst.sub measurable_snd)).mul (hu.comp measurable_fst)
  have he (x : ℝ) : (∫ y, ‖G (x,y)‖) = (∫ z, ‖k z‖)*‖u x‖ := by
    simp only [G,norm_mul]
    rw [integral_mul_const,integral_sub_left_eq_self (fun z : ℝ => ‖k z‖) volume x]
  have hg : Integrable G (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (ki.comp_sub_left x).mul_const (u x),?_⟩
    simp_rw [he]
    exact hi.norm.const_mul _
  have hj : Integrable (fun y => v y*sample k u y) :=
    hg.integral_prod_right.bdd_mul hv.aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hj,?_,?_⟩
  · have hL : 0 ≤ L := (abs_nonneg _).trans (hb 0)
    apply (integral_mono hj.norm (hg.norm.integral_prod_right.const_mul L)
      (fun y => by
        rw [norm_mul]
        exact mul_le_mul (hb _) (norm_integral_le_integral_norm _) (norm_nonneg _) hL)).trans_eq
    rw [integral_const_mul,← integral_integral_swap hg.norm]
    simp_rw [he]
    rw [integral_const_mul,mul_assoc]
  let F := fun z : ℝ × ℝ => v z.2*G z
  have hf : Integrable F (volume.prod volume) :=
    hg.bdd_mul (hv.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun z => hb z.2)
  have hr := (integral_prod F hf).symm.trans (integral_prod_symm F hf)
  unfold F G at hr
  simp_rw [integral_const_mul] at hr
  change _ = (∫ x, spread k v x*u x)
  refine hr.symm.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only [spread]
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by ring

abbrev Field := ℝ × ℝ → ℝ
abbrev area (c d : ℝ) := (spanTime c d).prod (volume : Measure ℝ)
def row (F : Field) (t x : ℝ) := F (t,x)
def smear (k : ℝ → ℝ) (U : Field) (z : ℝ × ℝ) := sample k (row U z.1) z.2
def pair (k : ℝ → ℝ) (V U : Field) (z : ℝ × ℝ) := V z * smear k U z

theorem row_meas {U : Field} (hu : Measurable U) (t : ℝ) : Measurable (row U t) :=
  hu.comp (measurable_const.prodMk measurable_id)

theorem smear_meas {U : Field} (hk : Measurable k) (hu : Measurable U) :
    Measurable (smear k U) := by
  let G := fun z : (ℝ × ℝ) × ℝ => k (z.2-z.1.2) * U (z.1.1,z.2)
  have hm : Measurable G := (hk.comp (measurable_snd.sub measurable_fst.snd)).mul
    (hu.comp (measurable_fst.fst.prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem adjoint {U V : Field} (hk : Measurable k) (ki : Integrable k)
    (hu : Measurable U) (hi : Integrable U (area c d)) (hv : Measurable V)
    (hb : ∀ᵐ t ∂spanTime c d, ∀ x, |V (t,x)| ≤ L) :
    Integrable (pair k V U) (area c d) ∧
    ∀ᵐ t ∂spanTime c d, (∫ y, pair k V U (t,y)) = (∫ x, spread k (row V t) x*U (t,x)) := by
  have hh := (hi.prod_right_ae.and hb).mono fun t ht =>
    duality hk ki (row_meas hu t) ht.1 (row_meas hv t) ht.2
  have hm : Measurable (pair k V U) := hv.mul (smear_meas hk hu)
  refine ⟨(integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hh.mono fun _ h => h.1,?_⟩,
    hh.mono fun _ h => h.2.2⟩
  refine (hi.norm.integral_prod_left.const_mul (L*(∫ z, ‖k z‖))).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [hh] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact ht.2.1

end Chain

end
end LSV.Calibration.CIR
