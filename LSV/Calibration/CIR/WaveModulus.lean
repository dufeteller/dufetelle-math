/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveGaussian

/-!
# Uniform spatial moduli for the oscillatory construction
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


def Sup (f : Field) := ∃ B ≥ 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |f (t,x)| ≤ B

structure Modulus (s : ℝ) (f : Field) : Prop where
  bound : Sup f
  osc : ∃ K ≥ 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ x y, |f (t,x)-f (t,y)| ≤ K*|x-y|^s

theorem Modulus.constant (s : ℝ) (hf : Sup f)
    (h : ∀ t x y, f (t,x) = f (t,y)) : Modulus s f := by
  refine ⟨hf,0,le_rfl,fun t _ x y => ?_⟩
  rw [h t x y,sub_self,abs_zero,zero_mul]

theorem Modulus.const (s a : ℝ) : Modulus s (fun _ => a) :=
  Modulus.constant s ⟨|a|,abs_nonneg _,fun _ _ _ => le_rfl⟩ (fun _ _ _ => rfl)

theorem Modulus.add (hf : Modulus s f) (hg : Modulus s g) :
    Modulus s (fun z => f z+g z) := by
  obtain ⟨⟨B,hB,hb⟩,C,hC,hc⟩ := hf
  obtain ⟨⟨L,hL,hl⟩,M,hM,hm⟩ := hg
  refine ⟨⟨B+L,by positivity,fun t ht x => (abs_add_le _ _).trans
    (add_le_add (hb t ht x) (hl t ht x))⟩,C+M,by positivity,fun t ht x y => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hc t ht x y) (hm t ht x y))

theorem Modulus.mul (hf : Modulus s f) (hg : Modulus s g) :
    Modulus s (fun z => f z*g z) := by
  obtain ⟨⟨B,hB,hb⟩,C,hC,hc⟩ := hf
  obtain ⟨⟨L,hL,hl⟩,M,hM,hm⟩ := hg
  refine ⟨⟨B*L,by positivity,fun t ht x => ?_⟩,B*M+C*L,by positivity,fun t ht x y => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hb t ht x) (hl t ht x) (abs_nonneg _) hB
  rw [show f (t,x)*g (t,x)-f (t,y)*g (t,y) =
      f (t,x)*(g (t,x)-g (t,y))+(f (t,x)-f (t,y))*g (t,y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_right_comm C L]
  exact add_le_add (mul_le_mul (hb t ht x) (hm t ht x y) (abs_nonneg _) hB)
    (mul_le_mul (hc t ht x y) (hl t ht y) (abs_nonneg _) (by positivity))

theorem Modulus.inv (hf : Modulus s f) (ha : 0 < a)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, a ≤ f (t,x)) : Modulus s (fun z => (f z)⁻¹) := by
  obtain ⟨K,hK,hk⟩ := hf.osc
  refine ⟨⟨a⁻¹,by positivity,fun t ht x => ?_⟩,K/(a*a),by positivity,fun t ht x y => ?_⟩
  · rw [abs_inv,abs_of_pos (ha.trans_le (h t ht x))]
    exact inv_anti₀ ha (h t ht x)
  have hx := ha.trans_le (h t ht x)
  have hy := ha.trans_le (h t ht y)
  rw [inv_sub_inv hx.ne' hy.ne',abs_div,abs_mul,abs_of_pos hx,abs_of_pos hy,
    abs_sub_comm (f (t,y)),div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (hk t ht x y) (by positivity)
    (mul_le_mul (h t ht x) (h t ht y) ha.le hx.le)

theorem modulus_of_lip (hf : Sup f) (hs : s ≤ 1) (ha : 0 ≤ a)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ x y, |f (t,x)-f (t,y)| ≤ a*|x-y|) (hs' : 0 ≤ s) :
    Modulus s f := by
  obtain ⟨B,hB,hb⟩ := hf
  refine ⟨⟨B,hB,hb⟩,max a (B+B),by positivity,fun t ht x y => ?_⟩
  rcases le_total |x-y| 1 with hh|hh
  · refine (h t ht x y).trans (mul_le_mul (le_max_left _ _) ?_ (abs_nonneg _) (by positivity))
    by_cases hz : x=y
    · simp only [hz,sub_self,abs_zero]; positivity
    simpa using rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr hz)) hh hs
  exact ((abs_sub _ _).trans (add_le_add (hb _ ht x) (hb _ ht y))).trans
    ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) (one_le_rpow hh hs')))

end Wave
end
end LSV.Calibration.CIR
