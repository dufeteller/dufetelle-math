/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.MarkedItoChronologicalCovariance

/-! Restriction of an actual finite-energy Itô integral to a deterministic time cell. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

open LSV

/-- A finite-energy Itô integral restricted to a time cell agrees with
the increment of the original integral throughout that cell. The cell
integrand vanishes before its left endpoint. -/
theorem finiteEnergyIto_increment_eq_cell
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W J K : Icc (0 : ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W G K)
    (hJM : Martingale J ℱ μ) (hKM : Martingale K ℱ μ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (a b : Icc (0 : ℝ) d.T) (hGa : ∀ s ∈ Ioc 0 a.val, ∀ ω, G s ω = 0)
    (hFG : ∀ s ∈ Ioc a.val b.val, ∀ ω, F s ω = G s ω)
    (hJc : ∀ᵐ ω ∂μ, Continuous (J · ω)) (hKc : ∀ᵐ ω ∂μ, Continuous (K · ω)) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc a b, J t ω-J a ω = K t ω := by
  let M := fun t ω => J t ω-K t ω
  have hM := hJ.sub hK hW₂
  have hMM : Martingale M ℱ μ := hJM.sub hKM
  have hKa : K a =ᵐ[μ] 0 := by
    have hIso := hK.isometry (hT := hT) hW hQ hW₂ a
    have hZ (ω : Ω) : (∫ s in Ioc 0 a.val,(G s ω)^2) = 0 := by
      calc
        _ = ∫ _ in Ioc (0 : ℝ) a.val, (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro s hs
          change (G s ω)^2 = 0
          rw [hGa s hs,pow_two,zero_mul]
        _ = 0 := integral_zero _ _
    simp_rw [hZ,integral_zero] at hIso
    have hKZero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun ω => sq_nonneg (K a ω)))
      (hK.integral_memLp a).integrable_sq).mp hIso
    exact hKZero.mono fun ω hω => sq_eq_zero_iff.mp hω
  have hFixed (t : Icc a b) : (fun ω => J t.val ω-J a ω) =ᵐ[μ] K t.val := by
    have hma : MemLp (M a) 2 μ := hM.integral_memLp a
    have hmt : MemLp (M t.val) 2 μ := hM.integral_memLp t.val
    have hProd := integral_martingale_mul_measurable_at hMM t.2.1 (hMM.stronglyMeasurable a) hma hmt
    have hSq := integral_square_sub_polarization μ (M t.val) (M a) hmt hma
    simp only [hProd,← pow_two] at hSq
    have hIso (s : Icc (0 : ℝ) d.T) : (∫ ω,(M s ω)^2 ∂μ) =
        ∫ ω,(∫ r in Ioc 0 s.val,(F r ω-G r ω)^2) ∂μ :=
      hM.isometry (hT := hT) hW hQ hW₂ s
    have hTime : (∫ ω,(∫ s in Ioc 0 t.val.val,(F s ω-G s ω)^2) ∂μ) =
        ∫ ω,(∫ s in Ioc 0 a.val,(F s ω-G s ω)^2) ∂μ := by
      apply integral_congr_ae
      have hTimeI := (hM.integrand_memLp.integrable_sq)
      have hSec := hTimeI.prod_right_ae
      filter_upwards [hSec] with ω hω
      have hRange : Ioc (0 : ℝ) t.val.val ⊆ Ioc 0 d.T := Ioc_subset_Ioc le_rfl t.val.2.2
      have hLoc : IntegrableOn (fun s => (F s ω-G s ω)^2) (Ioc 0 t.val.val) volume :=
        hω.mono_measure (Measure.restrict_mono hRange le_rfl)
      have hIv : IntervalIntegrable (fun s => (F s ω-G s ω)^2) volume 0 t.val.val :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le t.val.2.1).2 hLoc
      have hab' : a.val ≤ t.val.val := t.2.1
      have hFirst : IntervalIntegrable (fun s => (F s ω-G s ω)^2) volume 0 a.val := by
        apply hIv.mono_set
        rw [uIcc_of_le a.2.1,uIcc_of_le t.val.2.1]
        exact Icc_subset_Icc le_rfl hab'
      have hLast : IntervalIntegrable (fun s => (F s ω-G s ω)^2) volume a.val t.val.val := by
        apply hIv.mono_set
        rw [uIcc_of_le hab',uIcc_of_le t.val.2.1]
        exact Icc_subset_Icc a.2.1 le_rfl
      have hZero : (∫ s in a.val..t.val.val,(F s ω-G s ω)^2) = 0 := by
        rw [intervalIntegral.integral_of_le hab']
        calc
          _ = (∫ _ in Ioc a.val t.val.val, (0 : ℝ)) := by
            apply setIntegral_congr_fun measurableSet_Ioc
            intro s hs
            change (F s ω-G s ω)^2 = 0
            rw [hFG s ⟨hs.1,hs.2.trans t.2.2⟩,sub_self,pow_two,zero_mul]
          _ = 0 := integral_zero _ _
      have hSplit := intervalIntegral.integral_add_adjacent_intervals hFirst hLast
      rw [hZero,add_zero,intervalIntegral.integral_of_le a.2.1,
        intervalIntegral.integral_of_le t.val.2.1] at hSplit
      exact hSplit.symm
    have hZero : (∫ ω,(M t.val ω-M a ω)^2 ∂μ) = 0 := by
      rw [hSq,hIso t.val,hIso a,hTime]
      ring
    have hMa := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun ω => sq_nonneg _))
      (hmt.sub hma).integrable_sq).mp hZero
    filter_upwards [hKa,hMa] with ω hKω hMω
    have heq : (J t.val ω-K t.val ω)-(J a ω-K a ω) = 0 := sq_eq_zero_iff.mp hMω
    change K a ω = 0 at hKω
    linarith only [heq,hKω]
  obtain ⟨S,hSc,hSd⟩ := TopologicalSpace.exists_countable_dense (Icc a b)
  let : Countable S := hSc.to_subtype
  have hAll := ae_all_iff.mpr (fun t : S => hFixed t.val)
  filter_upwards [hAll,hJc,hKc] with ω hω hJω hKω
  intro t ht
  have he : EqOn (fun s : Icc a b => J s.val ω-J a ω) (fun s => K s.val ω) S :=
    fun s hs => hω ⟨s,hs⟩
  exact he.closure ((hJω.comp continuous_subtype_val).sub continuous_const)
    (hKω.comp continuous_subtype_val) (hSd ⟨t,ht⟩)

end DufetelleMath.MathematicalFinance
