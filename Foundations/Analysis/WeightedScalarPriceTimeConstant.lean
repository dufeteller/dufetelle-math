/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceTimeAssembly
import Foundations.Analysis.WeakDerivativeSections

/-! Spatial and temporal constants in the complete scalar weak price spaces. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

private theorem constant_priceWeakTest (c : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    -(∫ x, c*deriv φ x) = 0 := by
  have h := LSV.ac_weak_derivative_test (F := fun _ => c) (D := fun _ => 0)
    (fun _ _ => (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => c) _).absolutelyContinuousOnInterval)
    (ae_of_all _ fun x => (hasDerivAt_const x c).deriv) φ hφ hφC
  simpa only [zero_mul,integral_zero] using h.symm

variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
local notation "μ" => (volume : Measure ℝ).withDensity (ENNReal.ofReal ∘ w)
local notation "H" => (Lp ℝ 2 μ : Type)
variable [IsFiniteMeasure ((volume : Measure ℝ).withDensity (ENNReal.ofReal ∘ w))]
local notation "J[" n "]" => weightedScalarPriceJet hw hp n

/-- The order-zero value is constant and every positive-order derivative vanishes. -/
noncomputable def weightedScalarPriceJet_constant (n : ℕ) (c : ℝ) : J[n] := by
  let u := lp.single (E := fun _ : Fin (n+1) => H) ⊤ (0 : Fin (n+1)) (Lp.const 2 μ c)
  have h (k : Fin (n+1)) : u k =ᵐ[volume] fun _ => if k = 0 then c else 0 := by
    have hAC : volume ≪ μ := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
    by_cases hk : k = 0
    · subst k
      have he : u 0 = Lp.const 2 μ c := by simp [u]
      rw [he]
      exact (hAC.ae_eq (Lp.coeFn_const (p := 2) («μ» := μ) (c := c))).mono fun x hx =>
        hx.trans (ite_true c 0).symm
    · have he : u k = 0 :=
        lp.single_apply_ne (E := fun _ : Fin (n+1) => H) ⊤ 0 (Lp.const 2 μ c) hk
      rw [he]
      exact (hAC.ae_eq (Lp.coeFn_zero ℝ 2 μ)).mono fun x hx => hx.trans (ite_eq_right hk).symm
  refine ⟨u,(mem_weightedScalarPriceJet_iff hw hp n _).mpr ?_⟩
  intro k φ hφ hφC
  have hSuc : u k.succ =ᵐ[volume] (fun _ => 0) := by simpa only [ite_eq_right (Fin.succ_ne_zero k)] using h k.succ
  have hPred := h k.castSucc
  exact (integral_congr_ae (hSuc.mono fun x hx => congrArg (·*φ x) hx)).trans
    (by simpa only [zero_mul,integral_zero] using
      ((constant_priceWeakTest (if k.castSucc = 0 then c else 0) φ hφ hφC).symm.trans
        (congrArg Neg.neg ((integral_congr_ae (hPred.mono fun x hx => congrArg (·*deriv φ x) hx)).symm))))

@[simp]
theorem weightedScalarPriceJet_constant_value (n : ℕ) (c : ℝ) :
    (weightedScalarPriceJet_constant hw hp n c).val 0 = Lp.const 2 μ c := by
  change lp.single (E := fun _ : Fin (n+1) => H) ⊤ (0 : Fin (n+1)) (Lp.const 2 μ c) 0 = _
  simp

/-- The constant jet carries exactly the square norm of its value. -/
theorem norm_weightedScalarPriceJet_constant (n : ℕ) (c : ℝ) :
    ‖weightedScalarPriceJet_constant hw hp n c‖ = ‖Lp.const 2 μ c‖ :=
  lp.norm_single (by simp : (0 : ℝ≥0∞) < ⊤) _ _

variable {T : ℝ} (hT : 0 ≤ T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)

/-- A constant scalar field with the same representative in both time coordinates. -/
noncomputable def weightedScalarPriceTimeJet_constant (s : ℕ) (c : ℝ) : weightedScalarPriceTimeJet hw hp hT s := by
  let u : C(Θ,J[s]) := ContinuousMap.const _ (weightedScalarPriceJet_constant hw hp s c)
  let v : Lp (J[s+1] : Type) 2 τ := Lp.const 2 τ (weightedScalarPriceJet_constant hw hp (s+1) c)
  let R := weightedScalarPriceJet_restrict hw hp (Nat.le_succ s)
  have hr : R (weightedScalarPriceJet_constant hw hp (s+1) c) = weightedScalarPriceJet_constant hw hp s c := by
    apply weightedScalarPriceJet_value_injective hw hp s
    have he : (R (weightedScalarPriceJet_constant hw hp (s+1) c)).val 0 =
        (weightedScalarPriceJet_constant hw hp (s+1) c).val 0 := rfl
    exact he.trans ((weightedScalarPriceJet_constant_value hw hp (s+1) c).trans
      (weightedScalarPriceJet_constant_value hw hp s c).symm)
  refine ⟨(u,v),(mem_timeContinuousImageGraph_iff hT R _ _).mpr ?_⟩
  filter_upwards [Lp.coeFn_const (p := 2) («μ» := τ) (c := weightedScalarPriceJet_constant hw hp (s+1) c)] with t ht
  have hv : v t = weightedScalarPriceJet_constant hw hp (s+1) c := ht
  exact hr.symm.trans (congrArg R hv).symm

/-- The constant trace represents its value at all times. -/
theorem weightedScalarPriceTimeJet_constant_ae (s : ℕ) (c : ℝ) (t : Θ) :
    ((weightedScalarPriceTimeJet_constant hw hp hT s c).val.1 t).val 0 =ᵐ[volume] fun _ => c := by
  have hA : volume ≪ μ := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  change (weightedScalarPriceJet_constant hw hp s c).val 0 =ᵐ[volume] fun _ => c
  rw [weightedScalarPriceJet_constant_value]
  exact hA.ae_eq (Lp.coeFn_const (p := 2) («μ» := μ) (c := c))

/-- The time norm of a constant field uses only the price weight mass and
the elementary square-time factor. -/
theorem norm_weightedScalarPriceTimeJet_constant_le (s : ℕ) (c : ℝ) :
    ‖weightedScalarPriceTimeJet_constant hw hp hT s c‖ ≤ max 1 (Real.sqrt T)*‖Lp.const 2 μ c‖ := by
  let G := weightedScalarPriceJet_constant hw hp s c
  let W := weightedScalarPriceJet_constant hw hp (s+1) c
  have ht : (τ).real univ = T := by
    rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,
      sub_zero,ENNReal.toReal_ofReal hT]
  have hV : ‖Lp.const 2 τ W‖ ≤ Real.sqrt T*‖Lp.const 2 μ c‖ := by
    refine (Lp.norm_const_le (p := 2) («μ» := τ) (c := W)).trans_eq ?_
    rw [norm_weightedScalarPriceJet_constant,ht,Real.sqrt_eq_rpow]
    norm_num only [ENNReal.toReal_ofNat]
    exact mul_comm _ _
  have hCt : ‖ContinuousMap.const Θ G‖ ≤ ‖Lp.const 2 μ c‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => (norm_weightedScalarPriceJet_constant hw hp s c).le
  change max ‖ContinuousMap.const Θ G‖ ‖Lp.const 2 τ W‖ ≤ _
  exact max_le (hCt.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
    (hV.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

end DufetelleMath.Analysis
