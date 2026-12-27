/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceJet

/-! Read the strong and Bochner coordinates of complete scalar price time jets. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace DufetelleMath.Analysis

variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
variable {T : ℝ} (hT : 0 ≤ T)
local notation "H" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ w)) : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "J[" n "]" => weightedScalarPriceJet hw hp n
local notation "X[" s "]" => weightedScalarPriceTimeJet hw hp hT s

/-- Evaluate one derivative as a bounded linear coordinate. -/
noncomputable def weightedScalarPriceJet_coordinate (n : ℕ) (k : Fin (n+1)) : (J[n] : Type) →L[ℝ] H :=
  (lp.evalCLM ℝ (fun _ : Fin (n+1) => H) ⊤ k).comp (J[n]).subtypeL

@[simp]
theorem weightedScalarPriceJet_coordinate_apply (n : ℕ) (k : Fin (n+1)) (u : J[n]) :
    weightedScalarPriceJet_coordinate hw hp n k u = u.val k := rfl

/-- Each weak derivative has norm bounded by the jet norm. -/
theorem norm_weightedScalarPriceJet_coordinate_le (n : ℕ) (k : Fin (n+1)) :
    ‖weightedScalarPriceJet_coordinate hw hp n k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (lp.norm_apply_le_norm ENNReal.top_ne_zero u.val k).trans_eq (one_mul _).symm

/-- The order-`k` strongly continuous price coordinate. -/
noncomputable def weightedScalarPriceTimeJet_trace (s : ℕ) (u : X[s]) (k : Fin (s+1)) : C(Θ,H) :=
  ⟨fun t => weightedScalarPriceJet_coordinate hw hp s k (u.val.1 t),
    (weightedScalarPriceJet_coordinate hw hp s k).continuous.comp u.val.1.continuous⟩

/-- The order-`k` square-time price coordinate, including the highest derivative. -/
noncomputable def weightedScalarPriceTimeJet_bochner (s : ℕ) (u : X[s]) (k : Fin (s+2)) : Lp H 2 τ :=
  (weightedScalarPriceJet_coordinate hw hp (s+1) k).compLpL 2 τ u.val.2

/-- Uniform-in-time estimates pass to each of the strong price coordinates. -/
theorem norm_weightedScalarPriceTimeJet_trace_le (s : ℕ) (u : X[s]) (k : Fin (s+1)) :
    ‖weightedScalarPriceTimeJet_trace hw hp hT s u k‖ ≤ ‖u‖ := by
  refine (ContinuousMap.norm_le (weightedScalarPriceTimeJet_trace hw hp hT s u k) (norm_nonneg u)).mpr ?_
  intro t
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u.val.1 t).val k).trans
    ((ContinuousMap.norm_coe_le_norm u.val.1 t).trans (le_max_left _ _))

/-- Square-time estimates pass to each of the Bochner price coordinates. -/
theorem norm_weightedScalarPriceTimeJet_bochner_le (s : ℕ) (u : X[s]) (k : Fin (s+2)) :
    ‖weightedScalarPriceTimeJet_bochner hw hp hT s u k‖ ≤ ‖u‖ := by
  let E := weightedScalarPriceJet_coordinate hw hp (s+1) k
  have hE : ‖E.compLpL 2 τ‖ ≤ 1 := E.norm_compLpL_le.trans (norm_weightedScalarPriceJet_coordinate_le hw hp (s+1) k)
  exact ((E.compLpL 2 τ).le_opNorm u.val.2).trans
    ((mul_le_mul_of_nonneg_right hE (norm_nonneg _)).trans ((one_mul _).le.trans (le_max_right _ _)))

/-- Both coordinates below the highest price derivative represent the same field. -/
theorem weightedScalarPriceTimeJet_trace_bochner_ae (s : ℕ) (u : X[s]) (k : Fin (s+1)) :
    (fun t => weightedScalarPriceTimeJet_trace hw hp hT s u k (clampTimeInterval hT t)) =ᵐ[τ]
      weightedScalarPriceTimeJet_bochner hw hp hT s u k.castSucc := by
  let R := weightedScalarPriceJet_restrict hw hp (Nat.le_succ s)
  let E := weightedScalarPriceJet_coordinate hw hp (s+1) k.castSucc
  have hr := (mem_timeContinuousImageGraph_iff hT R _ _).mp u.prop
  have he := E.coeFn_compLpL u.val.2
  filter_upwards [hr,he] with t ht he
  exact (congrArg (fun z : J[s] => z.val k) ht).trans he.symm

/-- The weak spatial identities of the time-continuous representatives hold at every date. -/
theorem weightedScalarPriceTimeJet_trace_weakTest (s : ℕ) (u : X[s]) (t : Θ) (k : Fin s)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x, weightedScalarPriceTimeJet_trace hw hp hT s u k.succ t x*φ x) =
      -(∫ x, weightedScalarPriceTimeJet_trace hw hp hT s u k.castSucc t x*deriv φ x) :=
  (mem_weightedScalarPriceJet_iff hw hp s _).mp (u.val.1 t).prop k φ hφ hφC

/-- The spatial identities of the Bochner representatives hold simultaneously at almost every date. -/
theorem weightedScalarPriceTimeJet_bochner_weakTest (s : ℕ) (u : X[s]) :
    ∀ᵐ t ∂τ, ∀ (k : Fin (s+1)) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, weightedScalarPriceTimeJet_bochner hw hp hT s u k.succ t x*φ x) =
        -(∫ x, weightedScalarPriceTimeJet_bochner hw hp hT s u k.castSucc t x*deriv φ x) := by
  have he : ∀ᵐ t ∂τ, ∀ k : Fin (s+2), weightedScalarPriceTimeJet_bochner hw hp hT s u k t = (u.val.2 t).val k :=
    ae_all_iff.2 fun k => (weightedScalarPriceJet_coordinate hw hp (s+1) k).coeFn_compLpL u.val.2
  filter_upwards [he] with t ht
  intro k φ hφ hφC
  have hWeak := (mem_weightedScalarPriceJet_iff hw hp (s+1) _).mp (u.val.2 t).prop k φ hφ hφC
  exact (congrArg (fun z : H => ∫ x, z x*φ x) (ht k.succ)).trans
    (hWeak.trans (congrArg (fun z : H => -(∫ x, z x*deriv φ x)) (ht k.castSucc)).symm)

end DufetelleMath.Analysis
