/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarWeakBridge
import LSV.WeakTorusEntropyTestDensity

open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace LSV.FluxEstimates
noncomputable section

-- Generalize the existing interval test-jet argument to any compact
-- interval, with only sectionwise L1, not global L1 on parameter × R.
def scalarJetTests (l r : ℝ) :=
  {φ : LSV.scalarCompactTests // tsupport (φ : ℝ → ℝ) ⊆ Ioo l r}

def scalarJet (l r : ℝ) (φ : scalarJetTests l r) :
    C(Icc l r,ℝ) × C(Icc l r,ℝ) :=
  (⟨fun y => φ.val y,φ.val.property.1.continuous.comp continuous_subtype_val⟩,
   ⟨fun y => deriv (φ.val : ℝ → ℝ) y,
    (φ.val.property.1.continuous_deriv (by simp : (1:ℕ∞)≤∞)).comp continuous_subtype_val⟩)

theorem scalar_test_common_ae_interval
    {B : Type*} [MeasurableSpace B] (κ : Measure B)
    (u D : B×ℝ → ℝ) (l r : ℝ)
    (hu : ∀ᵐ b ∂κ, Integrable (fun x => u (b,x)) volume)
    (hD : ∀ᵐ b ∂κ, Integrable (fun x => D (b,x)) volume)
    (hw : ∀ φ : LSV.scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo l r →
      ∀ᵐ b ∂κ, (∫ x,D (b,x)*φ x) = -(∫ x,u (b,x)*deriv (φ : ℝ → ℝ) x)) :
    ∀ᵐ b ∂κ, ∀ φ : LSV.scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo l r →
      (∫ x,D (b,x)*φ x) = -(∫ x,u (b,x)*deriv (φ : ℝ → ℝ) x) := by
  let K := Icc l r
  let ν : Measure K := volume.comap Subtype.val
  let A := Set.range (scalarJet l r)
  let φ0 : scalarJetTests l r := ⟨⟨fun _ => 0,contDiff_const,by simp [HasCompactSupport]⟩,by simp⟩
  letI : Nonempty A := ⟨⟨scalarJet l r φ0,mem_range_self _⟩⟩
  let F : B → A → ℝ := fun b a =>
    (∫ x : K,u (b,x)*a.val.2 x ∂ν)+(∫ x : K,D (b,x)*a.val.1 x ∂ν)
  have hc : ∀ᵐ b ∂κ,Continuous (F b) := by
    filter_upwards [hu,hD] with b hb hd
    have hi : Integrable (fun x : K => u (b,x)) ν :=
      (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hb.integrableOn
    have hj : Integrable (fun x : K => D (b,x)) ν :=
      (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hd.integrableOn
    exact ((LSV.continuous_compact_L1_pairing _ hi).comp (continuous_snd.comp continuous_subtype_val)).add
      ((LSV.continuous_compact_L1_pairing _ hj).comp (continuous_fst.comp continuous_subtype_val))
  have hl (f : ℝ → ℝ) (φ : scalarJetTests l r) :
      (∫ x : K,f x*(scalarJet l r φ).1 x ∂ν)=∫ x,f x*φ.val x := by
    change (∫ x : K,(fun z : ℝ => f z*φ.val z) x ∂volume.comap Subtype.val)=_
    rw [integral_subtype_comap measurableSet_Icc (fun z : ℝ => f z*φ.val z)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : φ.val x=0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (Ioo_subset_Icc_self (φ.property h)))
    simp [hz]
  have hr (f : ℝ → ℝ) (φ : scalarJetTests l r) :
      (∫ x : K,f x*(scalarJet l r φ).2 x ∂ν)=∫ x,f x*deriv (φ.val : ℝ → ℝ) x := by
    change (∫ x : K,(fun z : ℝ => f z*deriv (φ.val : ℝ → ℝ) z) x ∂volume.comap Subtype.val)=_
    rw [integral_subtype_comap measurableSet_Icc (fun z : ℝ => f z*deriv (φ.val : ℝ → ℝ) z)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [deriv_of_notMem_tsupport (fun h => hx (Ioo_subset_Icc_self (φ.property h))),mul_zero]
  have he : ∀ a,∀ᵐ b ∂κ,F b a=0 := by
    intro a
    obtain ⟨φ,hφ⟩ := a.property
    filter_upwards [hw φ.val φ.property] with b hb
    dsimp [F]
    rw [← hφ]
    rw [hr (fun x => u (b,x)) φ, hl (fun x => D (b,x)) φ, hb]
    ring
  have hall := LSV.continuous_test_family_common_ae F hc he
  filter_upwards [hall] with b hb
  intro φ hφ
  have hh := hb ⟨scalarJet l r ⟨φ,hφ⟩,mem_range_self _⟩
  dsimp [F] at hh
  rw [hr (fun x => u (b,x)) ⟨φ,hφ⟩, hl (fun x => D (b,x)) ⟨φ,hφ⟩] at hh
  linarith

-- Countable exhaustion; the fixed-test identities must be derived from
-- the original joint weak derivative, not added to the public theorem.
theorem scalar_test_common_ae_whole
    {B : Type*} [MeasurableSpace B] (κ : Measure B)
    (u D : B×ℝ → ℝ)
    (hu : ∀ᵐ b ∂κ, Integrable (fun x => u (b,x)) volume)
    (hD : ∀ᵐ b ∂κ, Integrable (fun x => D (b,x)) volume)
    (hw : ∀ φ : LSV.scalarCompactTests,
      ∀ᵐ b ∂κ, (∫ x,D (b,x)*φ x) = -(∫ x,u (b,x)*deriv (φ : ℝ → ℝ) x)) :
    ∀ᵐ b ∂κ, LSV.HasWeakScalarDerivative (fun x => u (b,x)) (fun x => D (b,x)) := by
  have hN (n : ℕ) := scalar_test_common_ae_interval κ u D (-(n:ℝ)-1) ((n:ℝ)+1)
    hu hD (fun φ _ => hw φ)
  filter_upwards [hu,hD,ae_all_iff.mpr hN] with b hb hd hall
  refine ⟨hb.locallyIntegrable,hd.locallyIntegrable,?_⟩
  intro φ
  obtain ⟨R,hR⟩ := φ.property.2.isBounded.subset_closedBall (0:ℝ)
  obtain ⟨n,hn⟩ := exists_nat_gt R
  apply hall n φ
  intro x hx
  have hh := hR hx
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hh
  have hxa := abs_le.mp hh
  constructor <;> linarith
end
end LSV.FluxEstimates
