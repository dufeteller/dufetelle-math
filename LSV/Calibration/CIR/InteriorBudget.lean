import LSV.Calibration.CIR.InteriorMoment

/-!
# Truncated weighted mass as an integral on the plane
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}

open LogApprox (slab time price current ht hx)
variable {b e : Field} {l : ℝ}

open InteriorFlow
variable {f g : Field}

variable {N k : ℕ} {r : ℝ}


def weightedToll (c d : ℝ) (N : ℕ) (z : ℝ × ℝ) := z.1^m*U.clip c d (U.toll N) z

theorem clip_eq (H : Interior D c d) (hz : z.1 ∈ Icc c d) (f : Field) :
    U.clip c d f z = U.F.q.q z*f z ∧ 0 < U.F.q.q z :=
  ⟨indicator_of_mem (show z ∈ slab (Icc c d) from hz) _,
    U.F.q.positive _ ⟨H.pos.trans_le hz.1,hz.2.trans H.le⟩ _⟩

theorem clip_nonneg (H : Interior D c d) (hf : ∀ z, 0 ≤ f z) (z : ℝ × ℝ) :
    0 ≤ U.clip c d f z := by
  by_cases hz : z ∈ slab (Icc c d)
  · obtain ⟨he,hp⟩ := U.clip_eq (z := z) H hz f
    rw [he]
    exact mul_nonneg hp.le (hf z)
  simp [clip,indicator_of_notMem hz]

theorem weightedToll_nonneg (H : Interior D c d) (N : ℕ) (z : ℝ × ℝ) :
    0 ≤ U.weightedToll c d N z := by
  by_cases hz : z ∈ slab (Icc c d)
  · exact mul_nonneg (pow_nonneg (H.pos.trans_le hz.1).le _)
      (U.clip_nonneg H (fun x => zero_le_one.trans (U.toll_bounds N x).1) z)
  simp [weightedToll,clip,indicator_of_notMem hz]

theorem paid_plane (f : Field) :
    (Integrable f U.law ↔ Integrable (fun z => z.1^m*(U.F.q.q z*f z)) (Fisher.plane D.T)) ∧
    (∫ z, f z ∂U.law) = ∫ z, z.1^m*(U.F.q.q z*f z) ∂Fisher.plane D.T := by
  rw [law,(U.F.paid_transfer _).1,(U.F.paid_transfer _).2,Sequence.prices,
    (Fisher.density_transfer U.F.q U.F.equation.1 _).1,
    (Fisher.density_transfer U.F.q U.F.equation.1 _).2,U.power]
  simp only [mul_left_comm (U.F.q.q _) (_ ^ m)]
  exact ⟨trivial,trivial⟩

theorem weightedToll_budget (H : Interior D c d) (h : Budget U.law (U.toll N) K) :
    Budget volume (U.weightedToll c d N) K := by
  let f (z : ℝ × ℝ) := z.1^m*(U.F.q.q z*U.toll N z)
  have he : U.weightedToll c d N = (slab (Icc c d)).indicator f := by
    funext z
    by_cases hz : z ∈ slab (Icc c d) <;> simp [weightedToll,clip,hz,f]
  have hi : Integrable f (Fisher.plane D.T) := (U.paid_plane _).1.mp h.integrable
  have hm : MeasurableSet (slab (Icc c d)) := measurable_fst measurableSet_Icc
  rw [he]
  refine ⟨?_,?_⟩
  · rw [integrable_indicator_iff hm,IntegrableOn,volume_area]
    exact hi.mono_measure H.plane
  rw [integral_indicator hm,volume_area,← H.restrict]
  apply le_trans _ ((U.paid_plane _).2.symm.le.trans h.upper)
  apply setIntegral_le_integral hi
  filter_upwards [Fisher.dates D.T] with z hz
  exact mul_nonneg (pow_nonneg hz.1.le _) (mul_nonneg (U.F.q.positive _ hz z.2).le
    (zero_le_one.trans (U.toll_bounds N z).1))
end Quadratic.Construction
end
end LSV.Calibration.CIR
