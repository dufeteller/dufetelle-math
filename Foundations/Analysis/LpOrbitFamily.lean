/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LpOperatorFamily

/-! A uniformly bounded family of operators acts on a Bochner space
when its evaluation at each fixed vector is strongly measurable. -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞}

theorem aestronglyMeasurable_apply_of_orbits (A : α → E →L[ℝ] F)
    (hA : ∀ x, AEStronglyMeasurable (fun t => A t x) μ)
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun t => A t (f t)) μ := by
  classical
  have aux (g : α → E) (hg : StronglyMeasurable g) :
      AEStronglyMeasurable (fun t => A t (g t)) μ := by
    induction g, hg using StronglyMeasurable.induction' with
    | const c => exact hA c
    | @pcw u v s _ _ hs hu hv =>
      refine (AEStronglyMeasurable.piecewise hs hu.restrict hv.restrict).congr (ae_of_all _ fun t => ?_)
      by_cases ht : t ∈ s <;> simp [ht]
    | @lim u v _ _ hu hv =>
      exact aestronglyMeasurable_of_tendsto_ae atTop hu
        (ae_of_all _ fun t => ((A t).continuous.tendsto _).comp (hv t))
  exact (aux _ hf.stronglyMeasurable_mk).congr
    (hf.ae_eq_mk.symm.mono fun t ht => congrArg (A t) ht)

private theorem memLp_orbit (A : α → E →L[ℝ] F)
    (hA : ∀ x, AEStronglyMeasurable (fun t => A t x) μ) {C : ℝ}
    (hC : ∀ᵐ t ∂μ, ‖A t‖ ≤ C) (u : Lp E p μ) :
    MemLp (fun t => A t (u t)) p μ := by
  refine ((Lp.memLp u).norm.const_mul C).mono'
    (aestronglyMeasurable_apply_of_orbits A hA (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [hC] with t ht
  exact (A t).le_of_opNorm_le ht (u t)

variable [Fact (1 ≤ p)]

noncomputable def lpOrbitFamily (A : α → E →L[ℝ] F)
    (hA : ∀ x, AEStronglyMeasurable (fun t => A t x) μ) (C : ℝ)
    (hC : ∀ᵐ t ∂μ, ‖A t‖ ≤ C) : Lp E p μ →L[ℝ] Lp F p μ := by
  let Au (u : Lp E p μ) := (memLp_orbit A hA hC u).toLp (fun t => A t (u t))
  have ae (u : Lp E p μ) : Au u =ᵐ[μ] fun a => A a (u a) := MemLp.coeFn_toLp _
  let L : Lp E p μ →ₗ[ℝ] Lp F p μ :=
    { toFun := Au
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [ae (u + v), ae u, ae v, Lp.coeFn_add u v, Lp.coeFn_add (Au u) (Au v)] with a h₁ h₂ h₃ h₄ h₅
        simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply,map_add]
      map_smul' := fun r u => by
        apply Lp.ext
        filter_upwards [ae (r • u), ae u, Lp.coeFn_smul r u, Lp.coeFn_smul r (Au u)] with a h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply,h₁,h₂,h₃,h₄,Pi.smul_apply,map_smul] }
  refine L.mkContinuous C fun u => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [ae u,hC] with t ht hct
  change ‖Au u t‖ ≤ _
  rw [ht]
  exact (A t).le_of_opNorm_le hct (u t)

theorem lpOrbitFamily_ae (A : α → E →L[ℝ] F)
    (hA : ∀ x, AEStronglyMeasurable (fun t => A t x) μ) (C : ℝ)
    (hC : ∀ᵐ t ∂μ, ‖A t‖ ≤ C) (u : Lp E p μ) :
    lpOrbitFamily A hA C hC u =ᵐ[μ] fun t => A t (u t) :=
  MemLp.coeFn_toLp (memLp_orbit A hA hC u)

end DufetelleMath.Analysis
