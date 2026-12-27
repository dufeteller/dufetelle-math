/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Window

/-!
# Integrated bounds for moving segments on the real line
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace Window

theorem translate {f : ℝ → ℝ} (hi : Integrable f volume) (d : ℝ) :
    Integrable (fun y => f (y+d)) volume ∧ (∫ y, f (y+d)) = ∫ y, f y := by
  have hm := measurePreserving_add_right (volume : Measure ℝ) d
  have he := (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  exact ⟨(hm.integrable_comp_emb he).mpr hi,hm.integral_comp he f⟩

theorem line_slide {f : ℝ → ℝ} (hm : Measurable f) (hi : Integrable f volume)
    {d : ℝ} (hd : 0 ≤ d) :
    Integrable (fun y => ∫ z in Ioc y (y+d), f z) volume ∧
    (∫ y, ∫ z in Ioc y (y+d), f z) = d*(∫ z, f z) := by
  let G (p : ℝ × ℝ) := f (p.2+p.1)
  have he (y : ℝ) : (∫ u in Ioc 0 d, G (u,y)) = ∫ z in Ioc y (y+d), f z := by
    dsimp only [G]
    simp_rw [add_comm y]
    rw [shift hd,zero_add]
  have mg : Measurable G := hm.comp (measurable_snd.add measurable_fst)
  have hj : Integrable G ((volume.restrict (Ioc 0 d)).prod volume) := by
    refine (integrable_prod_iff mg.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun u => (translate hi u).1,?_⟩
    exact (integrable_const (∫ y, ‖f y‖)).congr (ae_of_all _ fun u =>
      (translate hi.norm u).2.symm)
  simp_rw [← he]
  refine ⟨hj.integral_prod_right,?_⟩
  rw [← integral_prod_symm G hj,integral_prod G hj]
  dsimp only [G]
  simp_rw [(translate hi _).2]
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,← Measure.real,volume_real_Ioc,
    sub_zero,max_eq_left hd,smul_eq_mul]

end Window

end
end LSV.Calibration.CIR
