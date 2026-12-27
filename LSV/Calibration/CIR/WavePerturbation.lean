/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveCompact

/-!
# A positive elliptic perturbation with a common spatial modulus
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}


def large : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
def small : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

theorem small_support : tsupport (⇑small) ⊆ Icc (-2:ℝ) 2 := by
  rw [small.tsupport_eq,Real.closedBall_eq_Icc]
  norm_num [small]

theorem large_support : tsupport (⇑large) ⊆ Icc (-3:ℝ) 3 := by
  rw [large.tsupport_eq,Real.closedBall_eq_Icc]
  norm_num [large]

theorem small_one (hx : |x| ≤ 1) : small x = 1 :=
  small.one_of_mem_closedBall (by simpa [small,Real.dist_eq] using hx)

def Inside (f : Field) := ∀ t x, 2 < |x| → f (t,x) = 0

def relative (f : Field) : Field := fun z => f z * reciprocal large z

theorem relative_id (hf : Inside f) (ht : 0 ≤ t) (x : ℝ) :
    relative f (t,x) * base (t,x) = f (t,x) := by
  unfold relative reciprocal
  rcases le_or_gt |x| 2 with hx|hx
  · have h : large x = 1 := large.one_of_mem_closedBall (by simpa [large,Real.dist_eq] using hx)
    simp only [h]
    have := base_pos ht x
    field_simp
  simp [hf t x hx]

def density (f : Field) (a : ℝ) : Field := fun z => base z + a*f z
def coefficient (f g : Field) (a : ℝ) : Field :=
  fun z => (1+2*a*relative g z)*(1+a*relative f z)⁻¹

structure Admissible (f g : Field) (s a : ℝ) : Prop where
  positive : 0 < a
  law : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, 0 < density f a (t,x)
  identity : ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
    coefficient f g a (t,x) * density f a (t,x) = base (t,x) + 2*a*g (t,x)
  elliptic : Nonempty (Elliptic (coefficient f g a) 1)
  holder : Morrey.SpatialHolder 1 (coefficient f g a) s

theorem perturb (hs : s ∈ Icc (0:ℝ) 1) (hf : Regular s f) (hg : Regular s g)
    (hi : Inside f) (hj : Inside g) (hm : Measurable f) (hn : Measurable g) :
    ∃ a, Admissible f g s a := by
  have hc := reciprocal_regular large.contDiff large_support hs
  have hf' : Regular s (relative f) := hf.mul hc
  have hg' : Regular s (relative g) := hg.mul hc
  obtain ⟨M,hM,h₁⟩ := hf'.value.bound
  obtain ⟨N,hN,h₂⟩ := hg'.value.bound
  let a := 1/(4*(1+M+N))
  have ha : 0 < a := by unfold a; positivity
  have hu (t : ℝ) (ht : t ∈ Icc 0 1) (x : ℝ) :
      1+a*relative f (t,x) ∈ Icc (1/2:ℝ) (3/2) ∧
      1+2*a*relative g (t,x) ∈ Icc (1/2:ℝ) (3/2) := by
    have hh : a*(4*(1+M+N)) = 1 := one_div_mul_cancel (by positivity)
    have h₃ := abs_le.mp (h₁ t ht x)
    have h₄ := abs_le.mp (h₂ t ht x)
    have h₅ := mul_nonneg ha.le hN
    have h₆ := mul_nonneg ha.le hM
    exact ⟨⟨by nlinarith [h₃.1],by nlinarith [h₃.2]⟩,
      by nlinarith [h₄.1],by nlinarith [h₄.2]⟩
  have hq (t : ℝ) (ht : t ∈ Icc 0 1) (x : ℝ) :
      density f a (t,x) = (1+a*relative f (t,x))*base (t,x) := by
    rw [add_mul,one_mul,mul_assoc,relative_id hi ht.1]
    rfl
  have he : Regular s (coefficient f g a) :=
    ((Regular.const s 1).add ((Regular.const s (2*a)).mul hg')).mul
      (((Regular.const s 1).add ((Regular.const s a).mul hf')).inv
        (by norm_num : (0:ℝ) < 1/2) fun t ht x => (hu t ht x).1.1)
  refine ⟨a,ha,fun t ht x => ?_,fun t ht x => ?_,he.elliptic ?_ ?_,he.holder⟩
  · rw [hq t ht]
    exact mul_pos (lt_of_lt_of_le (by norm_num) (hu t ht x).1.1) (base_pos ht.1 x)
  · have hp : 0 < 1+a*relative f (t,x) := lt_of_lt_of_le (by norm_num) (hu t ht x).1.1
    rw [hq t ht,coefficient,mul_assoc,inv_mul_cancel_left₀ hp.ne',add_mul,one_mul,
      mul_assoc,relative_id hj ht.1]
  · have hh : Measurable (reciprocal large) :=
      ((show ContDiff ℝ ∞ (⇑large) from large.contDiff).continuous.measurable.comp measurable_snd).div base_meas
    exact (measurable_const.add (measurable_const.mul (hn.mul hh))).mul
      (measurable_const.add (measurable_const.mul (hm.mul hh))).inv
  · intro t ht x
    obtain ⟨h₁,h₂⟩ := hu t ht x
    have hp : 0 < 1+a*relative f (t,x) := lt_of_lt_of_le (by norm_num) h₁.1
    rw [coefficient,← div_eq_mul_inv,mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
    exact ⟨by linarith [h₁.2,h₂.1],by linarith [h₁.1,h₂.2]⟩

end Wave
end
end LSV.Calibration.CIR
