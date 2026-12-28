/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakScalarPriceJetLeibniz
import Foundations.Analysis.WeakScalarUnitIntervalBound
import Mathlib.Algebra.Order.ToIntervalMod

/-! Weak compact-test identities for the scalar Leibniz jets. -/

open Filter MeasureTheory Set
open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

private theorem scalarPriceJetProduct_ae_congr {u v u' v' : ℕ → ℝ → ℝ} (k : ℕ)
    (hu : ∀ i ≤ k, u i =ᵐ[volume] u' i) (hv : ∀ i ≤ k, v i =ᵐ[volume] v' i) :
    scalarPriceJetProduct u v k =ᵐ[volume] scalarPriceJetProduct u' v' k := by
  have pu : ∀ᵐ x ∂volume, ∀ i ∈ Finset.range (k+1), u i x = u' i x :=
    (eventually_all_finset _).mpr fun i hi => hu i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have pv : ∀ᵐ x ∂volume, ∀ i ∈ Finset.range (k+1), v (k-i) x = v' (k-i) x :=
    (eventually_all_finset _).mpr fun i _ => hv (k-i) (Nat.sub_le _ _)
  filter_upwards [pu,pv] with x hx hx'
  exact Finset.sum_congr rfl fun i hi => by rw [hx i hi,hx' i hi]

private theorem scalarPriceJetProduct_deriv_ae_of_ac {n k : ℕ} (hk : k < n)
    (u v : ℕ → ℝ → ℝ)
    (hu : ∀ i < n, ∀ a b, AbsolutelyContinuousOnInterval (u i) a b)
    (hv : ∀ i < n, ∀ a b, AbsolutelyContinuousOnInterval (v i) a b)
    (hu' : ∀ i < n, deriv (u i) =ᵐ[volume] u (i+1))
    (hv' : ∀ i < n, deriv (v i) =ᵐ[volume] v (i+1)) :
    deriv (scalarPriceJetProduct u v k) =ᵐ[volume] scalarPriceJetProduct u v (k+1) := by
  have hI (j : ℤ) := (scalarPriceJetProduct_AC_derivative u v (show (j : ℝ) ≤ (j : ℝ)+1 by linarith)
    hk (fun i hi => hu i hi _ _) (fun i hi => hv i hi _ _)
    (fun i hi => ae_restrict_of_ae (hu' i hi)) (fun i hi => ae_restrict_of_ae (hv' i hi))).2
  have hJ : ∀ᵐ x ∂volume, ∀ j : ℤ, x ∈ Ioc (j : ℝ) ((j : ℝ)+1) →
      deriv (scalarPriceJetProduct u v k) x = scalarPriceJetProduct u v (k+1) x :=
    ae_all_iff.mpr fun j => (ae_restrict_iff' measurableSet_Ioc).mp (hI j)
  filter_upwards [hJ] with x hx
  have hh : x ∈ ⋃ j : ℤ, Ioc (j : ℝ) ((j : ℝ)+1) := by rw [iUnion_Ioc_intCast ℝ]; exact mem_univ x
  obtain ⟨j,hj⟩ := mem_iUnion.mp hh
  exact hx j hj

/-- Finite scalar weak jets satisfy the ordinary Leibniz weak tests. The
proof picks locally absolutely continuous representatives at all nonterminal orders. -/
theorem scalarPriceJetProduct_weakTest {n k : ℕ} (hk : k < n) (u v : ℕ → ℝ → ℝ)
    (hu : ∀ i ≤ n, LocallyIntegrable (u i) volume) (hv : ∀ i ≤ n, LocallyIntegrable (v i) volume)
    (hDu : ∀ i < n, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u (i+1) x*φ x) = -(∫ x, u i x*deriv φ x))
    (hDv : ∀ i < n, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, v (i+1) x*φ x) = -(∫ x, v i x*deriv φ x))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x, scalarPriceJetProduct u v (k+1) x*φ x) =
      -(∫ x, scalarPriceJetProduct u v k x*deriv φ x) := by
  have repr (f : ℕ → ℝ → ℝ) (hf : ∀ i ≤ n, LocallyIntegrable (f i) volume)
      (ht : ∀ i < n, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, f (i+1) x*φ x) = -(∫ x, f i x*deriv φ x)) :
      ∃ r : ℕ → ℝ → ℝ, (∀ i, f i =ᵐ[volume] r i) ∧
        (∀ i < n, ∀ a b, AbsolutelyContinuousOnInterval (r i) a b) ∧
        (∀ i < n, deriv (r i) =ᵐ[volume] r (i+1)) := by
    have E (i : ℕ) (hi : i < n) := exists_weakScalar_unitIntervalBound (f i) (f (i+1))
      (hf i hi.le) (hf (i+1) (Nat.succ_le_of_lt hi)) (ht i hi)
    let r (i : ℕ) := if hi : i < n then (E i hi).choose else f i
    have hr (i : ℕ) : f i =ᵐ[volume] r i := by
      by_cases hi : i < n
      · simpa only [r,dite_eq_left hi] using (E i hi).choose_spec.1
      · rw [show r i = f i from dite_eq_right hi]
    refine ⟨r,hr,?_,?_⟩
    · intro i hi
      simpa only [r,dite_eq_left hi] using (E i hi).choose_spec.2.1
    · intro i hi
      have hd : deriv (r i) =ᵐ[volume] f (i+1) := by
        rw [show r i = (E i hi).choose from dite_eq_left hi]
        exact (E i hi).choose_spec.2.2.1
      exact hd.trans (hr (i+1))
  obtain ⟨U,hU,hUac,hUder⟩ := repr u hu hDu
  obtain ⟨V,hV,hVac,hVder⟩ := repr v hv hDv
  have H (a b : ℝ) (hab : a ≤ b) : AbsolutelyContinuousOnInterval (scalarPriceJetProduct U V k) a b :=
    (scalarPriceJetProduct_AC_derivative U V hab hk (fun i hi => hUac i hi _ _)
      (fun i hi => hVac i hi _ _) (fun i hi => ae_restrict_of_ae (hUder i hi))
        (fun i hi => ae_restrict_of_ae (hVder i hi))).1
  have hAC (a b : ℝ) : AbsolutelyContinuousOnInterval (scalarPriceJetProduct U V k) a b := by
    rcases le_total a b with hab | hba
    · exact H a b hab
    · exact (H b a hba).symm
  have he (l : ℕ) : scalarPriceJetProduct u v l =ᵐ[volume] scalarPriceJetProduct U V l :=
    scalarPriceJetProduct_ae_congr l (fun i _ => hU i) (fun i _ => hV i)
  have hp := LSV.ac_weak_derivative_test hAC (scalarPriceJetProduct_deriv_ae_of_ac hk U V hUac hVac hUder hVder) φ hφ hφC
  exact (integral_congr_ae ((he (k+1)).mono fun x hx => congrArg (·*φ x) hx)).trans
    (hp.trans (congrArg Neg.neg ((integral_congr_ae ((he k).mono fun x hx => congrArg (·*deriv φ x) hx)).symm)))

end DufetelleMath.Analysis
