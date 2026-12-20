import Foundations.Analysis.WeakScalarUnitIntervalBound
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Reconstruction and price-band bounds for weak Banach-valued derivatives. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Recover a continuous Banach-valued primitive from weak price tests, and
bound the representative on unit intervals by its Bochner square norms. -/
theorem exists_weakBanach_unitIntervalBound (f g : ℝ → X)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hWeak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x • g x) = -(∫ x, deriv φ x • f x)) :
    ∃ F : ℝ → X, f =ᵐ[volume] F ∧ Continuous F ∧
      (∀ a x, F x = F a+∫ t in a..x, g t) ∧
      ∀ a : ℝ, MemLp f 2 (volume.restrict (Ioc a (a+1))) → MemLp g 2 (volume.restrict (Ioc a (a+1))) →
        ∀ x ∈ Icc a (a+1), ‖F x‖ ≤ Real.sqrt (∫ t in a..(a+1), ‖f t‖^2)+
          Real.sqrt (∫ t in a..(a+1), ‖g t‖^2) := by
  let G (x : ℝ) := ∫ t in 0..x, g t
  have hI (p q : ℝ) : IntervalIntegrable g volume p q :=
    intervalIntegrable_iff.2 ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hcG : Continuous G := intervalIntegral.continuous_primitive hI 0
  let bump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let η := bump.normed volume
  have hη : Continuous η := bump.continuous_normed
  have hηC : HasCompactSupport η := bump.hasCompactSupport_normed
  have hη₁ : ∫ x, η x = 1 := bump.integral_normed
  let c := ∫ t, η t • (f t-G t)
  let F (t : ℝ) := c+G t
  have hcF : Continuous F := continuous_const.add hcG
  have hpoint (L : X →L[ℝ] ℝ) : ∀ᵐ x ∂volume, L (f x) = L (F x) := by
    have hl (q : ℝ → X) (hq : LocallyIntegrable q volume) : LocallyIntegrable (fun x => L (q x)) volume :=
      fun x => L.integrableAtFilter_comp (hq x)
    have hmap (L' : X →L[ℝ] ℝ) {q : ℝ → X} (hq : LocallyIntegrable q volume) {φ : ℝ → ℝ}
        (hφ : Continuous φ) (hφC : HasCompactSupport φ) :
        (∫ x, L' (q x)*φ x) = L' (∫ x, φ x • q x) := by
      rw [← L'.integral_comp_comm (hq.integrable_smul_left_of_hasCompactSupport hφ hφC)]
      exact integral_congr_ae (ae_of_all _ fun x => by
        change L' (q x)*φ x = L' (φ x • q x)
        rw [L'.map_smul,smul_eq_mul,mul_comm])
    obtain ⟨d,hd,_,_⟩ := LSV.weak_derivative_has_ac_representative
      (fun x => L (f x)) (fun x => L (g x)) (hl f hf) (hl g hg) (by
        intro φ hφ hφC
        rw [hmap L hg hφ.continuous hφC,
          hmap L hf ((contDiff_infty_iff_deriv.mp hφ).2.continuous) hφC.deriv,
          hWeak φ hφ hφC,L.map_neg])
    have hd' : ∀ᵐ x ∂volume, L (f x-G x) = d := hd.mono fun x hx => by
      change L (f x) = d+(∫ t in 0..x, L (g t)) at hx
      rw [L.intervalIntegral_comp_comm (hI 0 x)] at hx
      rw [L.map_sub,hx,add_sub_cancel_right]
    have hCd : L c = d := by
      change L (∫ t, η t • (f t-G t)) = d
      have hηfg : Integrable (fun t => η t • (f t-G t)) :=
        (hf.sub hcG.locallyIntegrable).integrable_smul_left_of_hasCompactSupport hη hηC
      rw [← L.integral_comp_comm hηfg]
      calc
        _ = ∫ t, η t*d := integral_congr_ae (hd'.mono fun t ht => by
          change L (η t • (f t-G t)) = η t*d
          rw [L.map_smul,smul_eq_mul,ht])
        _ = _ := by rw [integral_mul_const,hη₁,one_mul]
    exact hd'.mono fun x hx => by
      change L (f x) = L (c+G x)
      rw [L.map_sub,sub_eq_iff_eq_add] at hx
      rw [L.map_add,hCd,hx]
  have hEq : f =ᵐ[volume] F := by
    refine ae_eq_of_integral_contDiff_smul_eq hf hcF.locallyIntegrable fun φ hφ hφC => ?_
    apply sub_eq_zero.mp
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro L
    rw [L.map_sub,← L.integral_comp_comm (hf.integrable_smul_left_of_hasCompactSupport hφ.continuous hφC),
      ← L.integral_comp_comm (hcF.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hφC)]
    apply sub_eq_zero.mpr
    exact integral_congr_ae ((hpoint L).mono fun x hx => by
      change L (φ x • f x) = L (φ x • F x)
      rw [L.map_smul,L.map_smul,hx])
  have he (a x : ℝ) : F x = F a+∫ t in a..x, g t := by
    change c+(∫ t in 0..x, g t) = c+(∫ t in 0..a, g t)+(∫ t in a..x, g t)
    rw [add_assoc,intervalIntegral.integral_add_adjacent_intervals (hI 0 a) (hI a x)]
  refine ⟨F,hEq,hcF,he,?_⟩
  intro a hf₂ hg₂ x hx
  have hEq' : f =ᵐ[volume.restrict (Ioc a (a+1))] F := ae_restrict_of_ae hEq
  have hF₂ := (memLp_congr_ae hEq').mp hf₂
  have hF := norm_le_L2_of_unit_intervalPrimitive F g a x hx (fun t _ => he a t) hF₂ hg₂
  have hInt : (∫ t in a..(a+1), ‖F t‖^2) = ∫ t in a..(a+1), ‖f t‖^2 := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ a+1),intervalIntegral.integral_of_le (by linarith : a ≤ a+1)]
    exact integral_congr_ae (hEq'.mono fun t ht => congrArg (fun r : X => ‖r‖^2) ht.symm)
  exact hF.trans_eq (by rw [hInt])

end DufetelleMath.Analysis
