/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogMoments

/-!
# High powers of a compactly supported spatial bump for rough time derivatives
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}


def base (r x : ℝ) := bump (x/r)
def kernel (N : ℕ) (r x : ℝ) := base r x^N
def mix (N : ℕ) (r : ℝ) (q : ℝ → ℝ) (x : ℝ) :=
  ∫ y, kernel N r (x-y)*q y
def mass (N : ℕ) (r : ℝ) := ∫ y, kernel N r y
def mean (N : ℕ) (r : ℝ) (q : ℝ → ℝ) (x : ℝ) := mix N r q x / mass N r

theorem base_range (r x : ℝ) : base r x ∈ Icc (0:ℝ) 1 :=
  ⟨(entropyScalarBump 0).nonneg,(entropyScalarBump 0).le_one⟩

theorem full (N : ℕ) (hr : 0 < r) (hy : y ∈ ball (r/2) x) : kernel N r (x-y) = 1 := by
  have he : |(x-y)/r| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,abs_sub_comm]
    linarith [mem_ball.mp hy]
  rw [kernel,base,bump_one he,one_pow]

theorem vanish (hn : N ≠ 0) (hr : 0 < r) (hx : r ≤ |x|) : kernel N r x = 0 := by
  rw [kernel,base,bump_zero (by rw [abs_div,abs_of_pos hr]; exact (one_le_div hr).mpr hx),
    zero_pow hn]

theorem support (hn : N ≠ 0) (hr : 0 < r) : tsupport (kernel N r) ⊆ ball r 0 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  change x ∈ ball r 0
  rw [mem_ball,sub_zero]
  exact le_of_not_gt fun h => hx (vanish hn hr h.le)

theorem kernel_smooth (N : ℕ) (r : ℝ) : ContDiff ℝ ∞ (kernel N r) :=
  (bump_smooth.comp (contDiff_id.div_const r)).pow _

theorem kernel_deriv (N : ℕ) :
    ∃ B ≥ (1:ℝ), ∀ r > (0:ℝ), ∀ x, r*|deriv (kernel N r) x| ≤ B*base r x^(N-1) := by
  obtain ⟨B,hB⟩ := (entropyScalarBump 0).hasCompactSupport.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.mp bump_smooth).2.continuous
  refine ⟨max 1 (N*B),le_max_left _ _,fun r hr x => ?_⟩
  have he : HasDerivAt (base r) (deriv bump (x/r)*(1/r)) x :=
    ((bump_smooth.differentiable (by simp) _).hasDerivAt.comp x ((hasDerivAt_id' x).div_const r))
  have hg : deriv (kernel N r) x = (N:ℝ)*base r x^(N-1)*(deriv bump (x/r)*(1/r)) :=
    (he.pow _).deriv
  have hp := (base_range r x).1
  rw [hg,abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg N),
    abs_of_nonneg (pow_nonneg hp _),abs_of_pos (by positivity : 0 < 1/r)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hp _))
  have hu : |deriv bump (x/r)| ≤ B := hB _
  calc
    _ = N*|deriv bump (x/r)| *base r x^(N-1) := by field_simp
    _ ≤ _ := by gcongr

theorem mix_eq (hn : N ≠ 0) (hr : 0 < r) (q : ℝ → ℝ) (x : ℝ) :
    mix N r q x = ∫ y in ball r x, kernel N r (x-y)*q y := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
  have he := le_of_not_ge (mt mem_ball.mpr hy)
  rw [vanish hn hr (by rw [abs_sub_comm]; exact he),zero_mul]

theorem mix_lower (hn : N ≠ 0) (hr : 0 < r) (hq : Continuous q) (hp : ∀ x, 0 < q x)
    (x : ℝ) : localMass q (r/2) x ≤ mix N r q x := by
  have hi : IntegrableOn (fun y => kernel N r (x-y)*q y) (ball r x) :=
    (((kernel_smooth N r).continuous.comp (continuous_const.sub continuous_id)).mul
      hq).continuousOn.integrableOn_compact isCompact_Icc
  rw [mix_eq hn hr]
  have he : localMass q (r/2) x =
      ∫ y in ball (r/2) x, kernel N r (x-y)*q y := by
    exact setIntegral_congr_fun measurableSet_Icc fun y hy => by rw [full N hr hy,one_mul]
  rw [he]
  apply setIntegral_mono_set hi (ae_of_all _ fun y =>
    mul_nonneg (pow_nonneg (base_range _ _).1 _) (hp _).le)
  exact Eventually.of_forall fun y hy => mem_ball.mpr ((mem_ball.mp hy).trans (by linarith))

theorem mix_const (N : ℕ) (r a x : ℝ) : mix N r (fun _ => a) x = mass N r*a := by
  rw [mix,integral_mul_const,integral_sub_left_eq_self,mass]

theorem mass_pos (hn : N ≠ 0) (hr : 0 < r) : 0 < mass N r := by
  have he := (local_pos (half_pos hr) continuous_const (fun _ => one_pos) 0).trans_le
    (mix_lower hn hr continuous_const (fun _ => one_pos) _)
  rwa [mix_const,mul_one] at he

theorem mix_pos (hn : N ≠ 0) (hr : 0 < r) (hq : Continuous q) (hp : ∀ x, 0 < q x)
    (x : ℝ) : 0 < mix N r q x :=
  (local_pos (half_pos hr) hq hp x).trans_le (mix_lower hn hr hq hp x)

end LogApprox
end
end LSV.Calibration.CIR
