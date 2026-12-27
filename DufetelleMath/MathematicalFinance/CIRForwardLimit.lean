/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGeneratorForward

/-! Limits of the time integral in the weak forward equation. -/

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

/-- A uniform bound for the integrated generators suffices to pass
from compact tests to a price test in the time primitive. -/
theorem cirForwardEquation_limit {T : ℝ} (hT : 0 < T)
    (v : ℕ → Icc (0 : ℝ) T → ℝ) (b : ℕ → ℝ → ℝ)
    (w : Icc (0 : ℝ) T → ℝ) (d : ℝ → ℝ) (K : ℝ)
    (he : ∀ n, IntegrableOn (b n) (Ioc 0 T) ∧ ∀ t : Icc (0 : ℝ) T,
      v n t - v n ⟨0,le_rfl,hT.le⟩ = ∫ s in Ioc 0 t.val, b n s)
    (hv : ∀ t, Tendsto (fun n => v n t) atTop (𝓝 (w t)))
    (hb : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ n, ‖b n s‖ ≤ K)
    (hd : ∀ᵐ s ∂volume.restrict (Ioc 0 T), Tendsto (fun n => b n s) atTop (𝓝 (d s))) :
    IntegrableOn d (Ioc 0 T) ∧ ∀ t : Icc (0 : ℝ) T,
      w t - w ⟨0,le_rfl,hT.le⟩ = ∫ s in Ioc 0 t.val, d s := by
  have hm := fun n => (he n).1.aestronglyMeasurable
  have hl := hd
  have hi : IntegrableOn (fun _ => K) (Ioc 0 T) := integrableOn_const (by simp)
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_,?_⟩
  · exact (hd.and hb).mono fun s hs =>
      le_of_tendsto hs.1.norm (Eventually.of_forall hs.2)
  intro t
  have ht : Ioc 0 t.val ⊆ Ioc 0 T := Ioc_subset_Ioc_right t.prop.2
  have hb' := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 t.val))
    (F := b) (f := d) (fun _ => K)
    (fun n => ((he n).1.mono_set ht).aestronglyMeasurable) (hi.mono_set ht)
    (fun n => (hb.filter_mono (ae_mono (Measure.restrict_mono ht le_rfl))).mono fun _ hs => hs n)
    (hl.filter_mono (ae_mono (Measure.restrict_mono ht le_rfl)))
  exact tendsto_nhds_unique (((hv t).sub (hv ⟨0,le_rfl,hT.le⟩)).congr'
    (Eventually.of_forall fun n => (he n).2 t)) hb'

end DufetelleMath.MathematicalFinance
