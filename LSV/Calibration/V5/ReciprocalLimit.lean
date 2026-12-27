/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalVariation

/-!
# Identification of the reciprocal along a common subsequence
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV.Calibration.V5
noncomputable section

open ProbabilityTheory
namespace CIRLoading
namespace Mesh

variable {T : ℝ} {s t : Icc (0:ℝ) T}

theorem identity (hT : 0 ≤ T) (hst : s ≤ t) (g : ℝ)
    {Y M : Icc (0:ℝ) T → ℝ} (hc : Continuous Y) (hp : ∀ u, 0 < Y u)
    (hM : Continuous M) {b q : ℝ → ℝ}
    (hbm : Measurable b) (hbi : IntegrableOn b (Ioc 0 T))
    (hqm : Measurable q) (hqi : IntegrableOn q (Ioc 0 T))
    (he : ∀ u v, Y v-Y u = M v-M u + (primitive b v-primitive b u))
    {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) {z : ℝ}
    (h₁ : Tendsto (fun n => ∑ k ∈ Finset.range (f n+1),
      ((inc hst M (f n) k)^2 - inc hst (primitive q) (f n) k)) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => ∑ k ∈ Finset.range (f n+1),
      curvature g (Y (uniformIntervalSubdivision s t hst (f n) k)) *
      ((inc hst M (f n) k)^2 - inc hst (primitive q) (f n) k)) atTop (𝓝 0))
    (h₃ : Tendsto (fun n => z - ∑ k ∈ Finset.range (f n+1),
      slope g (Y (uniformIntervalSubdivision s t hst (f n) k)) * inc hst M (f n) k)
      atTop (𝓝 0)) :
    reciprocal g (Y t) - reciprocal g (Y s) =
      z + (∫ x in Ioc s.val t.val,slope g (Y (scalarTimeClamp T hT x))*b x) +
        (∫ x in Ioc s.val t.val,curvature g (Y (scalarTimeClamp T hT x))*q x) := by
  let τ := uniformIntervalSubdivision s t hst
  let C := fun p : Icc (0:ℝ) T × Icc (0:ℝ) T => g^2/((Y p.1)^2*Y p.2)
  have hc' : Continuous C := continuous_const.div
    (((hc.comp continuous_fst).pow 2).mul (hc.comp continuous_snd))
    (fun p => (mul_pos (sq_pos_of_pos (hp p.1)) (hp p.2)).ne')
  have hs : Continuous (fun u => slope g (Y u)) :=
    continuous_const.div (hc.pow 2) (fun u => (sq_pos_of_pos (hp u)).ne')
  have hk : Continuous (fun u => curvature g (Y u)) :=
    continuous_const.div (hc.pow 3) (fun u => (pow_pos (hp u) 3).ne')
  have h₄ := vanish hst (fun p => C p-curvature g (Y p.1)) (hc'.sub (hk.comp continuous_fst))
    (fun u => by simp only [C,curvature,← pow_succ,sub_self]) hf
    (a := fun n k => (inc hst M n k)^2) (square_bound hst h₁)
  have h₅ := vanish hst (fun p => C p*(Y p.2-Y p.1+(M p.2-M p.1)))
    (hc'.mul (((hc.comp continuous_snd).sub (hc.comp continuous_fst)).add
      ((hM.comp continuous_snd).sub (hM.comp continuous_fst))))
    (fun u => by simp) hf (a := inc hst (primitive b)) (Eventually.of_forall
      (fun n => variation hst hbi (f n)))
  have hb := (clock hT hst hs hbm hbi).comp hf
  have hq := (clock hT hst hk hqm hqi).comp hf
  have ha := (((((tendsto_const_nhds (x := z) |>.sub h₃).add hb).add hq).add h₂).add h₄).add h₅
  simp only [sub_zero,add_zero] at ha
  refine tendsto_nhds_unique (f := fun _ : ℕ => reciprocal g (Y t)-reciprocal g (Y s))
    tendsto_const_nhds (ha.congr' (Eventually.of_forall ?_))
  intro n
  rw [← telescope hst (fun u => reciprocal g (Y u)) (f n)]
  simp only [Function.comp_apply,sub_sub_cancel,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have e := cell g _ _ _ _ (hp (τ (f n) k)) (hp (τ (f n) (k+1))) (he _ _)
  dsimp only [inc,C,τ] at *
  rw [e]
  ring

end Mesh
end CIRLoading

end
end LSV.Calibration.V5
