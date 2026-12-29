/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingReferenceTilt

/-! Dominated convergence of the two nonzero components of a factor jet. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Z" => ℝ × ℝ
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {f g : ι → ℝ → ℝ} {a b F G : ℝ → ℝ}

theorem cirFactorPair_norm_le (z : Z)
    (hf : ‖a z.2‖ ≤ ‖F z.2‖) (hg : ‖b z.2‖ ≤ ‖G z.2‖) :
    ‖cirFactorPair a b z‖ ≤ ‖cirFactorPair F G z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three,Fin.sum_univ_three]
  exact add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hf 2) le_rfl)
    (pow_le_pow_left₀ (norm_nonneg _) hg 2)

omit [l.IsCountablyGenerated] in
theorem cirFactorPair_tendsto (z : Z) (hf : Tendsto (fun i => f i z.2) l (𝓝 (a z.2)))
    (hg : Tendsto (fun i => g i z.2) l (𝓝 (b z.2))) :
    Tendsto (fun i => cirFactorPair (f i) (g i) z) l (𝓝 (cirFactorPair a b z)) := by
  have ht : Tendsto (fun i => ![f i z.2,(0:ℝ),g i z.2]) l (𝓝 ![a z.2,(0:ℝ),b z.2]) := by
    refine tendsto_pi_nhds.mpr ?_
    intro k
    fin_cases k
    · exact hf
    · exact tendsto_const_nhds
    · exact hg
  exact (PiLp.continuous_toLp (p:=2) (β:=fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp ht

/-- Dominated convergence for jets constant in the price variable. -/
theorem tendsto_cirFactorPair_Lp {μ : Measure (ℝ × ℝ)}
    (u : ι → Lp E 2 μ) (v : Lp E 2 μ)
    (hm : MemLp (cirFactorPair F G) 2 μ)
    (hu : ∀ i, u i =ᵐ[μ] cirFactorPair (f i) (g i)) (hv : v =ᵐ[μ] cirFactorPair a b)
    (hb : ∀ i, ∀ᵐ z ∂μ, ‖f i z.2‖ ≤ ‖F z.2‖ ∧ ‖g i z.2‖ ≤ ‖G z.2‖)
    (ht : ∀ y, Tendsto (fun i => f i y) l (𝓝 (a y)) ∧ Tendsto (fun i => g i y) l (𝓝 (b y))) :
    Tendsto u l (𝓝 v) := by
  have hI := ((hm.norm.add (Lp.memLp v).norm).integrable_sq)
  refine tendsto_Lp_two_of_dominated_convergence u v (fun i => cirFactorPair (f i) (g i))
    _ (fun i => (hu i).symm) hI (Eventually.of_forall fun i => ?_) ?_
  · filter_upwards [hb i] with z hz
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add_left (cirFactorPair_norm_le z hz.1 hz.2) _)) 2
  · filter_upwards [hv] with z hz
    rw [hz]
    exact cirFactorPair_tendsto z (ht z.2).1 (ht z.2).2

end DufetelleMath.MathematicalFinance
