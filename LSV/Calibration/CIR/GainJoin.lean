/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RelativeMerge

/-!
# Gluing both Lᵐ flux estimates along the dyadic time bands
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic hiding kernel
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

open Fisher (kernel kernel_smooth kernel_compact kernel_support kernel_mass kernel_integrable)

open LSV.Interval (PriceDensity SectionDerivative)
open Fisher (smoothed times plane Section convolution_integrable)
variable {D : V5.Data} (H : V5.Target D) (P : PriceDensity D.T Q) (hQ : PriceEquation D.a D.T Q)

open Flux (radius radius_pos radius_le radius_limit)
open V5 (scoreCost measurable_scoreCost)
variable {n j : ℕ} {τ : ℝ}

variable {J : Field} {A : ℝ≥0∞}

variable {g : Field} {m : ℕ}

open Flux (line cost)
variable {W V : ℕ → Field}



def patch (T : ℝ) (r : ℝ → ℝ) (W : ℝ → ℕ → Field) (n : ℕ) : Field :=
  fun z => if z.1 ∈ Ioc 0 T then W (r z.1) n z else 0

variable {u : ℝ → ℝ}

theorem patch_meas (ht : 0 < T) (hu : ∀ j, ∀ t ∈ interval T j, u t = edge T j)
    {G : ℝ → ℕ → Field} (hg : ∀ j, Measurable (G (edge T j) n)) :
    Measurable (patch T u G n) := by
  intro E hE
  have he : patch T u G n ⁻¹' E =
      ((Prod.fst ⁻¹' Ioc 0 T)ᶜ ∩ (fun _ : Pt => (0:ℝ)) ⁻¹' E) ∪
      ⋃ j, (Prod.fst ⁻¹' interval T j) ∩ G (edge T j) n ⁻¹' E := by
    ext z
    simp only [mem_preimage,patch,mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion]
    by_cases hz : z.1 ∈ Ioc 0 T
    · simp only [hz,ite_true,not_true,false_and,false_or]
      constructor
      · intro hh
        rw [cover ht] at hz
        obtain ⟨j,hj⟩ := mem_iUnion.mp hz
        exact ⟨j,hj,by rwa [hu j _ hj] at hh⟩
      rintro ⟨j,hj,h⟩
      rwa [hu j _ hj]
    simp only [hz,ite_false,not_false_eq_true,true_and]
    exact ⟨Or.inl,fun h => h.elim id fun ⟨j,hj,_⟩ => (hz (by
      rw [cover ht];exact mem_iUnion.mpr ⟨j,hj⟩)).elim⟩
  rw [he]
  exact ((measurable_fst measurableSet_Ioc).compl.inter (measurable_const hE)).union
    (MeasurableSet.iUnion fun j => (measurable_fst measurableSet_Ioc).inter (hg j hE))

def Whole (T : ℝ) (Q : ℝ → ProbabilityMeasure ℝ) (m : ℕ) (B : ℝ) (f : Field) :=
  Measurable f ∧ (∀ᵐ t ∂times T, Integrable (fun x => |f (t,x)|^(m:ℝ)) (Q t : Measure ℝ)) ∧
  IntegrableOn (pricePower Q m f) (Ioc 0 T) ∧ (∫ t in Ioc 0 T, pricePower Q m f t) ≤ B

def total (T B : ℝ) := ∑' j, B * edge T j

theorem whole (ht : 0 < T) {G : ℕ → Field} (hf : Measurable f)
    (he : ∀ j, ∀ t ∈ interval T j, ∀ x, f (t,x) = G j (t,x))
    (hg : ∀ j, Power Q (edge T j) m B (G j)) : Whole T Q m (total T B) f := by
  have hl (j : ℕ) : Paid (edge T j) B (pricePower Q m f) := by
    have hh : pricePower Q m f =ᵐ[volume.restrict (interval T j)] pricePower Q m (G j) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
      simp only [pricePower,he j t ht']
    exact ⟨(hg j).2.1.congr hh.symm,(integral_congr_ae hh).le.trans (hg j).2.2⟩
  refine ⟨hf,?_,paid_sum ht (fun t ht' => mul_nonneg (pow_nonneg ht'.1.le _)
    (integral_nonneg fun _ => by positivity)) hl⟩
  unfold times
  rw [cover ht]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro j
  filter_upwards [ae_restrict_mem measurableSet_Ioc,(hg j).1] with t ht' hi
  simp only [he j t ht']
  exact hi

end Morrey

end
end LSV.Calibration.CIR
