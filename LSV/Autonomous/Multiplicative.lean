/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.Selection
import LSV.Corollaries.HalfLine
import LSV.Corollaries.HestonData

/-!
# Multiplicative volatility with mean reversion and two finite moments
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

/-- The factor in Remark 1. Correlation may still depend on price. -/
structure Multiplicative where
  T : ℝ
  Tpos : 0 < T
  a : ℝ × ℝ → ℝ
  ma : Measurable a
  κ : ℝ
  θ : ℝ
  σ : ℝ
  hk : 0 < κ
  ht : 0 < θ
  hs : 0 < σ
  ρ : ℝ × ℝ → ℝ
  mr : Measurable ρ
  ρmax : ℝ
  gap : ρmax < 1
  corr : ∀ t ∈ Icc 0 T, ∀ x, |ρ (t,x)| ≤ ρmax

open Corollaries Corollaries.Powers
namespace Multiplicative
variable (H : Multiplicative) {m y : ℝ}

def model : Model where
  T := H.T
  T_pos := H.Tpos
  I := Ioi 0
  isOpen := isOpen_Ioi
  interval := ordConnected_Ioi
  anchor := 1
  anchor_mem := (one_pos : (0:ℝ) < 1)
  a := H.a
  b := fun w => H.κ * (H.θ - w.2.2)
  eta := fun w => H.σ * w.2.2
  V := fun w => w.2.2
  rho := fun w => H.ρ (w.1,w.2.1)
  ma := H.ma
  mb := by fun_prop
  meta' := by fun_prop
  mV := measurable_snd.snd
  mrho := H.mr.comp (measurable_fst.prodMk measurable_snd.fst)
  eta_pos := fun _ _ _ _ hy => mul_pos H.hs hy
  V_pos := fun _ _ _ _ hy => hy
  normalized := ⟨1,one_pos,fun _ _ _ => ⟨le_rfl,by simp⟩⟩
  rhoStar := H.ρmax
  rho_lt := H.gap
  correlation := fun _ ht _ _ _ => H.corr _ ht _

def jet : Sections H.model H.model.eta where
  l := fun _ => 0
  sy := fun _ => H.σ
  ry := fun _ => 0
  ly := fun w => w.2.2⁻¹
  ml := measurable_const
  ms := measurable_const
  mr := measurable_const
  my := by fun_prop
  price := ae_of_all _ fun _ => ae_of_all _ fun y => sec_const _ (log y)
  factor := by
    refine ae_of_all _ fun t => ae_of_all _ fun x =>
      ⟨?_,Or.inl ⟨sec_const _ (H.ρ (t,x)),HestonData.log_section⟩⟩
    refine ⟨fun y => H.σ*y,EventuallyEq.rfl,fun _ _ _ _ => ?_,ae_of_all _ fun y => ?_⟩
    · exact (contDiff_const.mul contDiff_id).contDiffOn.absolutelyContinuousOnInterval
    simpa using (hasDerivAt_id' y).const_mul H.σ

theorem square_le (hm : 2 < m) (hy : 0 < y) : y^2 ≤ y^m + y^(-m) := by
  rcases le_total 1 y with h|h
  · rw [← Real.rpow_two]
    exact (rpow_le_rpow_of_exponent_le h hm.le).trans (le_add_of_nonneg_right (by positivity))
  rw [← Real.rpow_two]
  exact (rpow_le_rpow_of_exponent_ge hy h (by linarith : -m ≤ 2)).trans
    (le_add_of_nonneg_left (by positivity))

def cost (m : ℝ) :=
  1 + m*H.κ*H.θ + m*(m-1)*H.σ^2/2 + m*H.κ + m*(m+1)*H.σ^2/2

theorem generator (hm : 2 < m) (hy : 0 < y) :
    H.κ*(H.θ-y)*W₁ m m y + (H.σ*y)^2/2*W₂ m m y + W m m y ≤ H.cost m * W m m y := by
  have he : H.κ*(H.θ-y)*W₁ m m y + (H.σ*y)^2/2*W₂ m m y =
      m*H.κ*H.θ*y^(m-1) - m*H.κ*y^m - m*H.κ*H.θ*y^(-m-1) + m*H.κ*y^(-m) +
        m*(m-1)*H.σ^2/2*y^m + m*(m+1)*H.σ^2/2*y^(-m) := by
    unfold W₁ W₂
    rw [Real.rpow_sub_one hy.ne' (m-1),Real.rpow_sub_one hy.ne' (-m-1),
      Real.rpow_sub_one hy.ne' m,Real.rpow_sub_one hy.ne' (-m)]
    field_simp
    ring
  have ha : y^(m-1) ≤ W m m y := by
    rcases le_total 1 y with h|h
    · exact (rpow_le_rpow_of_exponent_le h (by linarith : m-1 ≤ m)).trans (large hy)
    exact (rpow_le_one hy.le h (by linarith)).trans (one hy)
  have hk := H.hk
  have ht := H.ht
  have hm' : 0 < m := by linarith
  have hb : 0 < m-1 := by linarith
  have hl : y^m ≤ W m m y := large hy
  have hs : y^(-m) ≤ W m m y := small hy
  rw [he]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ m*H.κ*H.θ),
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ m*(m-1)*H.σ^2/2),
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ m*H.κ),
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ m*(m+1)*H.σ^2/2),
    show 0 ≤ m*H.κ*y^m by positivity,show 0 ≤ m*H.κ*H.θ*y^(-m-1) by positivity]


/-- The confinement cost is the potential itself. Near zero the most
singular generator term has a favorable sign. -/
def potential (hm : 2 < m) : Potential H.model where
  U := fun w => W m m w.2
  R := fun w => W m m w.2
  Ut := fun _ => 0
  Uy := fun w => W₁ m m w.2
  Uyy := fun w => W₂ m m w.2
  mU := by unfold W; fun_prop
  mR := by unfold W; fun_prop
  mt := measurable_const
  my := by unfold W₁; fun_prop
  myy := by unfold W₂; fun_prop
  continuous := by
    intro f hf
    have hu (a : ℝ) : ContinuousOn (fun w : ℝ × ℝ => w.2^a)
        (Icc 0 H.T ×ˢ Ioi 0) := fun w hw =>
      (continuous_snd.continuousAt.rpow_const (Or.inl (ne_of_gt hw.2))).continuousWithinAt
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact (continuousOn_const.add (hu m)).add (hu (-m))
    · exact continuousOn_const
    · exact (continuousOn_const.mul (hu _)).sub (continuousOn_const.mul (hu _))
    exact (continuousOn_const.mul (hu _)).add (continuousOn_const.mul (hu _))
  dt := fun t _ y _ => (hasDerivAt_const t (W m m y)).hasDerivWithinAt
  dy := fun _ _ _ hy => deriv₁ m m hy
  dyy := fun _ _ _ hy => deriv₂ m m hy
  c := 1
  C := H.cost m
  c_pos := one_pos
  C_pos := by
    have := H.hk
    have := H.ht
    have hm' : 0 < m := by linarith
    have hb : 0 < m-1 := by linarith
    unfold cost
    positivity
  lower := by
    intro t ht y hy
    change 1 + 1*y^2 ≤ W m m y
    unfold W
    linarith only [square_le hm (show 0 < y from hy)]
  upper := fun _ _ _ _ => le_rfl
  drift := by
    intro t ht x y hy
    rw [zero_add]
    exact H.generator hm hy
  proper := by
    intro N
    let M := max 1 N
    have hp : 0 < m := by linarith
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hl : 0 < M^(1/m) := by positivity
    refine ⟨Icc (M^(1/m))⁻¹ (M^(1/m)),isCompact_Icc,
      fun z hz => lt_of_lt_of_le (inv_pos.mpr hl) hz.1,?_⟩
    intro t ht y hy h
    change 0 < y at hy
    have hu : W m m y ≤ M := h.trans (le_max_right _ _)
    constructor
    · have hh : y⁻¹^m ≤ M := by
        rw [Real.inv_rpow hy.le,← Real.rpow_neg hy.le]
        exact (small hy).trans hu
      simpa only [inv_inv] using (inv_le_inv₀ hl (inv_pos.mpr hy)).mpr
        (Series.root_le (inv_pos.mpr hy) hp hh)
    exact Series.root_le hy hp ((large hy).trans hu)
  envelope := by
    intro ε he
    obtain ⟨C,hC,h⟩ := total_bound (by linarith : 0 < m/2) m m 0 0
    refine ⟨C*exp (2/(ε*(1/2))),by positivity,fun t ht y hy => ?_⟩
    change 0 < y at hy
    have hb : (1/2:ℝ)*(y^2+y^(-m)) ≤ W m m y := by
      unfold W
      linarith [square_le hm hy,rpow_pos_of_pos hy m]
    have hu := (h y hy).trans (mul_le_mul_of_nonneg_left
      (Powers.envelope (by norm_num : (0:ℝ) < 1/2) he hy hb) hC.le)
    rw [← mul_assoc] at hu
    refine le_trans ?_ hu
    unfold total
    simp only [neg_zero,zero_mul,abs_zero,add_zero]
    exact le_trans (add_le_add_left (add_le_add_left (le_abs_self _) _) _) (le_abs_self _)

/-- Initial polynomial and inverse moments at the same order m. -/
def Initial (μ : ProbabilityMeasure (ℝ × ℝ)) (m : ℝ) : Prop :=
  (∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 < w.2) ∧
  Integrable (fun w => exp w.1) (μ : Measure (ℝ × ℝ)) ∧
  Integrable (fun w => w.2^m) (μ : Measure (ℝ × ℝ)) ∧
  Integrable (fun w => w.2^(-m)) (μ : Measure (ℝ × ℝ))

theorem initial (hm : 2 < m) (hi : Initial μ m) : (H.potential hm).Initial μ :=
  ⟨hi.1,hi.2.1,((integrable_const 1).fun_add hi.2.2.1).fun_add hi.2.2.2⟩

end Multiplicative

end
end LSV.Interval
