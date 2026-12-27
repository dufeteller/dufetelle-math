/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ContinuousL2Multiplier

/-! Bounded multipliers on nested square-integrable spaces with continuous time slices. -/

open Filter MeasureTheory

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MeasureTheory

variable {α T S : Type*} [MeasurableSpace α] [MeasurableSpace S]
    {μ : Measure α} {τ : Measure S} [TopologicalSpace T] [FirstCountableTopology T]
    {b : T → α → ℝ} {C : ℝ}

local notation "H" => (Lp ℝ 2 μ : Type _)
local notation "E" => (Lp H 2 τ : Type _)

/-- Multiply an arbitrary Bochner path by a field continuous in its parameter
at almost every spatial point, with no regularity of the spatial slices beyond
measurability and no separability hypothesis on the ambient space. -/
theorem exists_bochnerL2Multiplier_of_ae_continuous
    (hm : ∀ t, AEStronglyMeasurable (b t) μ)
    (hb : ∀ t, ∀ᵐ z ∂μ, ‖b t z‖ ≤ C)
    (hc : ∀ᵐ z ∂μ, Continuous (fun t => b t z)) (hC : 0 ≤ C)
    {r : S → T} (hr : AEStronglyMeasurable r τ) :
    ∃ M : E →L[ℝ] E, ‖M‖ ≤ C ∧ ∀ u : E, ∀ᵐ s ∂τ, M u s =ᵐ[μ] fun z => b (r s) z * u s z := by
  let A (t : T) : H →L[ℝ] H := boundedRealLpMultiplier (hm t) (hb t)
  let F (u : E) (s : S) := A (r s) (u s)
  have hc' : Continuous (fun p : T × H => A p.1 p.2) :=
    continuous_boundedRealLpMultiplier_apply_ae (b := fun p : T × H => b p.1)
      (fun p => hm p.1) (fun p => hb p.1) (hc.mono fun _ h => h.comp continuous_fst) continuous_snd
  have hn (u : E) (s : S) : ‖F u s‖ ≤ C*‖u s‖ :=
    ((A (r s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (norm_boundedRealLpMultiplier_le (hm _) hC (hb _)) (norm_nonneg _))
  have hf (u : E) : MemLp (F u) 2 τ :=
    (Lp.memLp u).of_le_mul (hc'.comp_aestronglyMeasurable
      (hr.prodMk (Lp.aestronglyMeasurable u))) (ae_of_all _ (hn u))
  let M : E →ₗ[ℝ] E :=
    { toFun := fun u => (hf u).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add (hf u) (hf v)]
        apply MemLp.toLp_congr
        exact (Lp.coeFn_add u v).mono fun s hs =>
          (congrArg (A (r s)) hs).trans ((A (r s)).map_add _ _)
      map_smul' := fun c u => by
        rw [RingHom.id_apply,← MemLp.toLp_const_smul c (hf u)]
        apply MemLp.toLp_congr
        exact (Lp.coeFn_smul c u).mono fun s hs =>
          (congrArg (A (r s)) hs).trans ((A (r s)).map_smul c _) }
  have hM (u : E) : ‖M u‖ ≤ C*‖u‖ :=
    Lp.norm_le_mul_norm_of_ae_le_mul ((hf u).coeFn_toLp.mono fun s hs =>
      (congrArg norm hs).le.trans (hn u s))
  refine ⟨M.mkContinuous C hM,M.mkContinuous_norm_le hC hM,fun u => ?_⟩
  have he : M u =ᵐ[τ] F u := (hf u).coeFn_toLp
  change ∀ᵐ s ∂τ, M u s =ᵐ[μ] fun z => b (r s) z * u s z
  exact he.mono fun s hs => by
    rw [hs]
    exact boundedRealLpMultiplier_ae (hm _) (hb _) (u s)

end DufetelleMath.MeasureTheory
