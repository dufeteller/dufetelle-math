/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScoreBudget
import LSV.Calibration.V5.Global

/-!
# Time integration of the score powers up to the singular initial law
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {ε : ℝ} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {A : Stage P ι}

def Data.date (d : Data) (s : ℝ) : Ioc (0:ℝ) d.T :=
  if ht : s ∈ Ioc 0 d.T then ⟨s,ht⟩ else ⟨d.T,d.T_pos,le_rfl⟩

theorem Data.date_measurable (d : Data) : Measurable d.date := by
  refine Measurable.subtype_mk (f := fun s => (d.date s:ℝ)) ?_
  have he : (fun s => (d.date s : ℝ)) = fun s => if s ∈ Ioc 0 d.T then s else d.T := by
    funext s
    unfold date
    split <;> simp_all
  rw [he]
  exact Measurable.ite measurableSet_Ioc measurable_id measurable_const

@[simp] theorem Data.date_of_mem {s : ℝ} (hs : s ∈ Ioc 0 d.T) :
    d.date s = ⟨s,hs⟩ := by simp [date, hs]

namespace Stage.Projection
variable (J : Projection A Z ε) (φ : ι → smoothCompactTests)
  (m : ℝ → ι → ℝ)

def parameter (s : ℝ) := J.θ (d.date s,m s)

def sample (w : ℝ × ℝ) : Inputs d ι := (d.date w.1,J.parameter m w.1,w.2)

theorem sample_measurable (hm : Continuous m) : Measurable (J.sample m) :=
  (d.date_measurable.comp measurable_fst).prodMk
    ((J.continuous.measurable.comp ((d.date_measurable.prodMk hm.measurable).comp
      measurable_fst)).prodMk measurable_snd)

def powers (r : ℝ) (S : ℝ × ℝ → ℝ) (s : ℝ) :=
  ∫ x, A.powerMean φ r S (J.sample m (s,x)) ∂(Z.Q s : Measure ℝ)

theorem powers_measurable (eq : PriceEquation d.a d.T Z.Q) (hm : Continuous m)
    (r : ℝ) (S : ℝ × ℝ → ℝ) (hS : Measurable S) :
    Measurable (J.powers φ m r S) :=
  (scalar_narrow_pairing_measurable Z.Q eq.1 (A.powerMean φ r S ∘ J.sample m)
    ((A.powerMean_measurable φ r S hS).comp (J.sample_measurable m hm))).measurable

end Stage.Projection
/-- (50) for all finite-dimensional solutions simultaneously. In particular
the constants do not depend on the conditioning of the moment coordinates. -/
theorem ScoreData.uniform_powers (Y : ScoreData B Z.Q) (H : Target d)
    (eq : PriceEquation d.a d.T Z.Q) (hμ : P.Initial μ) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ {r : ℝ}, B.Allows r → ∃ C : ℝ,
      ∀ {ι : Type} [Fintype ι] (A : Stage P ι) (φ : ι → smoothCompactTests),
      A.L = L → A.test = (fun i => boundedTest (φ i)) →
      ∀ ε : ℝ, 0 < ε → ∀ (J : A.Projection Z ε) (m : ℝ → ι → ℝ),
      Continuous m → m 0 = A.initial μ → J.Solves φ m d.T →
      IntegrableOn (J.powers φ m r Y.S) (Ioc 0 d.T) ∧
        (∫ s in Ioc 0 d.T, J.powers φ m r Y.S s) ≤ C := by
  obtain ⟨L₁,hL₁,hk₁⟩ := Y.power_budget H
  obtain ⟨L₂,_,ℓ⟩ := Y.dissipates H
  refine ⟨max L₁ L₂,hL₁.trans_le (le_max_left _ _),?_⟩
  intro L hL r hr
  obtain ⟨K,hK,k⟩ := hk₁ hr
  refine ⟨(∫ s in Ioc 0 d.T, Y.powerSource r s) + K*Y.cap H L μ,?_⟩
  intro ι inst A φ hA hφ ε hε J m hm h₀ hs
  subst L
  obtain ⟨hl,hl'⟩ := max_le_iff.mp hL
  have ht : d.T ∈ Ioc 0 d.T := ⟨d.T_pos,le_rfl⟩
  obtain ⟨hi,he⟩ := J.initial_budget φ hφ (ℓ _ hl') hε eq hμ hm h₀ ht hs
  have hu := (A.atTime ⟨d.T,ht⟩).budget_nonneg (Z.Q d.T) (J.θ (⟨d.T,ht⟩,m d.T))
    (f := P.U) (fun y hy => zero_le_one.trans (P.lower _ (Ioc_subset_Icc_self ht) _ hy))
  have hd : (∫ s in Ioc 0 d.T, J.spent φ m s) ≤ Y.cap H A.L μ :=
    (le_add_of_nonneg_left (add_nonneg (mul_nonneg (half_pos A.positive).le hu)
      (mul_nonneg (half_pos hε).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)))).trans he
  have hj : IntegrableOn (Y.powerSource r) (Ioc 0 d.T) := by
    have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 d.T) := integrable_const _
    exact (hc.fun_add ((Y.finite.mono_set Ioc_subset_Icc_self).const_mul _)).const_mul _
  have hb : ∀ᵐ s ∂volume.restrict (Ioc 0 d.T),
      J.powers φ m r Y.S s ≤ Y.powerSource r s + K*J.spent φ m s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono_set (μ := volume) Ioc_subset_Icc_self) k] with s hst hks
    simp only [Stage.Projection.powers,Stage.Projection.sample,Stage.Projection.parameter,
      Stage.Projection.spent,Data.date_of_mem hst,dite_eq_left hst]
    exact (hks (A.atTime ⟨s,hst⟩) φ rfl hφ hl (J.θ (⟨s,hst⟩,m s))).2
  have hk := Integrable.fun_add hj (hi.const_mul K)
  have hp : IntegrableOn (J.powers φ m r Y.S) (Ioc 0 d.T) := by
    refine hk.mono' (J.powers_measurable φ m eq hm r _ Y.measurable).aestronglyMeasurable ?_
    filter_upwards [hb] with s h
    rwa [Real.norm_of_nonneg (show 0 ≤ J.powers φ m r Y.S s from
      integral_nonneg fun x => A.powerMean_nonneg φ r Y.S _)]
  refine ⟨hp,(integral_mono_ae hp hk hb).trans ?_⟩
  rw [integral_add hj (hi.const_mul _),integral_const_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hd hK.le) _

end
end LSV.Calibration.V5
