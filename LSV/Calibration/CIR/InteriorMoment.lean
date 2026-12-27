import LSV.Calibration.CIR.InteriorJensen

/-!
# Common moments controlling the density, its score and the price flux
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


def toll (N : ℕ) (z : ℝ × ℝ) := 1+|U.F.q.score z|^N+|U.J z|^N

theorem toll_meas (N : ℕ) : Measurable (U.toll N) :=
  (measurable_const.add (U.F.q.score_measurable.norm.pow_const N)).add (U.J_meas.norm.pow_const N)

theorem toll_bounds (N : ℕ) (z : ℝ × ℝ) :
    1 ≤ U.toll N z ∧ |U.F.q.score z|^N ≤ U.toll N z ∧ |U.J z/2|^N ≤ U.toll N z := by
  have hx := pow_nonneg (abs_nonneg (U.F.q.score z)) N
  have hj := pow_nonneg (abs_nonneg (U.J z)) N
  unfold toll
  refine ⟨by linarith,by linarith,?_⟩
  apply le_trans _ (show |U.J z|^N ≤ _ by linarith)
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_nonneg (U.J z)]

theorem uniform_toll (D : Market) (P : Parameters) (hn : 1 ≤ (N:ℝ)) (hm : (N:ℝ)/2 ≤ m) :
    ∃ B ≥ (0:ℝ), ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ {μ : ProbabilityMeasure (ℝ × ℝ)} (U : Construction (D.withTarget A) P μ m),
      Budget U.law (U.toll N) B := by
  obtain ⟨C,hC,h⟩ := D.H.uniform_scores D.pos hn
  let B := mass D.T m+LogApprox.fee D.T m N C*D.T+fluxMoment (Score.constant (D.target P)) D.T N C m
  refine ⟨max 0 B,le_max_left ..,?_⟩
  intro a A ha μ V
  have hu := h A ha V.F.equation V.F.q
  have he : Score.constant ((D.withTarget A).target P) = Score.constant (D.target P) := by
    simp only [Score.constant,Market.withTarget,Market.target,ha.2.1,ha.2.2]
  have hi := hu.2.mono fun _ hz => hz.2
  have hh := (V.one_budget.add (V.scalar_moment hm hC.le hu.1 hi)).add
    (V.flux_moment hn hm hC.le hu.1 hi)
  simp only [Real.rpow_natCast] at hh
  refine ⟨hh.integrable,hh.upper.trans ?_⟩
  rw [he]
  exact le_max_right ..

theorem toll_int (hn : N ≠ 0) (h : Budget U.law (U.toll N) K)
    (hf : Measurable f) (hw : ∀ z, |f z|^N ≤ U.toll N z) : Integrable f U.law := by
  apply h.integrable.mono' hf.aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs]
  rcases le_total |f z| 1 with hp|hp
  · exact hp.trans (U.toll_bounds N z).1
  exact (le_self_pow₀ hp hn).trans (hw z)

theorem xClip_int (H : Interior D c d) (hn : N ≠ 0) (h : Budget U.law (U.toll N) K) :
    Integrable (U.xClip c d) :=
  U.clip_int H U.F.q.score_measurable (U.toll_int hn h U.F.q.score_measurable
    fun z => (U.toll_bounds N z).2.1)

theorem jClip_int (H : Interior D c d) (hn : N ≠ 0) (h : Budget U.law (U.toll N) K) :
    Integrable (U.jClip c d) :=
  U.clip_int H (U.J_meas.div_const 2) (U.toll_int hn h (U.J_meas.div_const 2)
    fun z => (U.toll_bounds N z).2.2)
end Quadratic.Construction
end
end LSV.Calibration.CIR
