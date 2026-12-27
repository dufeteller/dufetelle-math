/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalCIR
import LSV.StrongExistence.ContinuousClockDensitySums
import LSV.StrongExistence.LocalExponentialIto
import Foundations.MeasureTheory.DensityRootConvergence

/-!
# Riemann sums and continuous weights vanishing along the diagonal
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV.Calibration.V5
noncomputable section

open ProbabilityTheory
namespace CIRLoading
namespace Mesh

variable {T : ℝ} {s t : Icc (0:ℝ) T}

def primitive (b : ℝ → ℝ) (u : Icc (0:ℝ) T) := ∫ x in Ioc 0 u.val, b x

def inc (hst : s ≤ t) (Y : Icc (0:ℝ) T → ℝ) (n k : ℕ) :=
  Y (uniformIntervalSubdivision s t hst n (k+1)) - Y (uniformIntervalSubdivision s t hst n k)

theorem telescope (hst : s ≤ t) (Y : Icc (0:ℝ) T → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), inc hst Y n k = Y t - Y s := by
  unfold inc
  rw [Finset.sum_range_sub (fun k => Y (uniformIntervalSubdivision s t hst n k))]
  simp only [uniformIntervalSubdivision_end,uniformIntervalSubdivision_zero]

theorem clock (hT : 0 ≤ T) (hst : s ≤ t)
    {G : Icc (0:ℝ) T → ℝ} (hc : Continuous G)
    {b : ℝ → ℝ} (hm : Measurable b) (hi : IntegrableOn b (Ioc 0 T)) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n+1), G (uniformIntervalSubdivision s t hst n k) *
      inc hst (primitive b) n k) atTop
      (𝓝 (∫ x in Ioc s.val t.val, G (scalarTimeClamp T hT x) * b x)) := by
  obtain ⟨R,hR⟩ := (isCompact_range hc).isBounded.exists_norm_le
  let μ : Measure Unit := Measure.dirac ()
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hh := tendsto_expected_clock_density_sums hT μ s t hst (fun u _ => G u)
    (fun x _ => b x) (hc.measurable.comp measurable_fst) (hm.comp measurable_snd)
    (hi.comp_snd μ) (ae_of_all _ (fun _ => hc)) R (ae_of_all _ (fun _ u => hR _ ⟨u,rfl⟩))
  simpa only [integral_const,probReal_univ,one_smul,integral_fun_snd (fun x => G (scalarTimeClamp T hT x) * b x),primitive,inc] using hh

theorem vanish (hst : s ≤ t) (F : Icc (0:ℝ) T × Icc (0:ℝ) T → ℝ)
    (hc : Continuous F) (hz : ∀ u, F (u,u) = 0)
    {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
    {a : ℕ → ℕ → ℝ} {B : ℝ}
    (hb : ∀ᶠ n in atTop, ∑ k ∈ Finset.range (f n+1), |a (f n) k| ≤ B) :
    let τ := uniformIntervalSubdivision s t hst
    Tendsto (fun n => ∑ k ∈ Finset.range (f n+1),
      F (τ (f n) k,τ (f n) (k+1))*a (f n) k) atTop (𝓝 0) := by
  intro τ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε / (|B| + 1)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) e he
  filter_upwards [hb,((uniform_mesh_tendsto_zero (t.val-s.val)).comp hf).eventually
    (gt_mem_nhds hδ)] with n hn hn'
  rw [Real.dist_eq,sub_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hw (k : ℕ) (hk : k ∈ Finset.range (f n+1)) :
      |F (τ (f n) k,τ (f n) (k+1))*a (f n) k| ≤ e*|a (f n) k| := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h : dist (τ (f n) k,τ (f n) (k+1)) (τ (f n) k,τ (f n) k) < δ := by
      rw [Prod.dist_eq,dist_self,max_lt_iff,Subtype.dist_eq,Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (τ (f n) k).val ≤ (τ (f n) (k+1)).val from
          uniformIntervalSubdivision_monotone s t hst _ (Nat.le_succ k))),
        uniformIntervalSubdivision_cell s t hst _ _ (Finset.mem_range.mp hk)]
      exact ⟨hδ,hn'⟩
    simpa only [Real.dist_eq,hz,sub_zero] using (hd h).le
  refine (Finset.sum_le_sum hw).trans_lt ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hn.trans (le_abs_self B)) he.le).trans_lt
    ((mul_lt_mul_of_pos_left (lt_add_one |B|) he).trans_eq (div_mul_cancel₀ _ (by positivity)))

end Mesh
end CIRLoading

end
end LSV.Calibration.V5
