/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeEnergyOperator

open MeasureTheory Set intervalIntegral

namespace DufetelleMath.Analysis

/-- The order-zero shift of the spatial form can be removed by exponential
reweighting, preserving the zero initial trace and surjectivity. -/
theorem timeEnergyOperator_surjective_of_shifted {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (J B : H →L[ℝ] E)
    (h : Function.Surjective (timeEnergyOperator (μ := volume.restrict (Ioc 0 T)) J 0 (B + J))) :
    Function.Surjective (timeEnergyOperator (μ := volume.restrict (Ioc 0 T)) J 0 B) := by
  intro F
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let fd (t : ℝ) := Real.exp (-t) • F t
  have ifd : MemLp fd 2 μ := by
    simpa only [fd, neg_one_mul] using memLp_exp_smul_on_interval (-1) (Lp.memLp F)
  let Fd := ifd.toLp fd
  obtain ⟨g, hg⟩ := h Fd
  obtain ⟨G, eU, eW⟩ := exists_zeroTraceTimeGraph_exp J 1 g
  refine ⟨G, ?_⟩
  have he : (timeEnergyOperator J 0 B G : Lp E 2 μ) = B.compLpL 2 μ G.val.1 + G.val.2 := rfl
  have hd : (B + J).compLpL 2 μ g.val.1 + g.val.2 = Fd := hg
  apply Lp.ext
  rw [he]
  filter_upwards [eU, eW, MemLp.coeFn_toLp ifd, Lp.coeFn_add (B.compLpL 2 μ G.val.1) G.val.2,
    B.coeFn_compLpL G.val.1, Lp.coeFn_add ((B + J).compLpL 2 μ g.val.1) g.val.2,
    (B + J).coeFn_compLpL g.val.1] with t hu hw hFd hA hAf hD hDf
  have eqd : (B + J) (g.val.1 t) + g.val.2 t = fd t := by
    have H := congrArg (fun z : Lp E 2 μ => z t) hd
    rw [hD] at H
    change ((B + J).compLpL 2 μ g.val.1) t + g.val.2 t = Fd t at H
    rwa [hDf, hFd] at H
  rw [hA]
  change (B.compLpL 2 μ G.val.1) t + G.val.2 t = F t
  rw [hAf, hu, hw, map_smul, ← smul_add, one_smul, one_mul]
  have inside : B (g.val.1 t) + (g.val.2 t + J (g.val.1 t)) = (B + J) (g.val.1 t) + g.val.2 t := by
    rw [add_apply]
    abel
  rw [inside, eqd]
  change Real.exp t • (Real.exp (-t) • F t) = F t
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

end DufetelleMath.Analysis
