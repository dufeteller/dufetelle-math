/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SmallMoment

/-!
# Young estimates for the temperature derivative in both regimes
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (w : Inputs ι) (B : Barrier A.P A.U)

theorem scale_young {δ : ℝ} (hd : 0 < δ) (k : ℝ) :
    k*A.dissipationScale w B ≤ δ*A.I w B + k^2/(4*δ)*(1+A.M w) := by
  have hm := A.M_pos w
  have hi := A.I_nonneg w B
  have h := sq_nonneg (2*δ*√(A.I w B) - k*√(1+A.M w))
  rw [sub_sq, mul_pow, mul_pow,mul_pow,sq_sqrt hi,sq_sqrt (by positivity : 0 ≤ 1+A.M w)] at h
  rw [dissipationScale,sqrt_mul (by positivity : 0 ≤ 1+A.M w),div_mul_eq_mul_div,
    ← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 4*δ)]
  linarith only [h]

theorem plain_entropy (hp : B.Polynomial) (hw : A.U.mode = .plain) {α : ℝ}
    (hα : 0 < α) (ha : α < min A.P.ν (1/2)) :
    A.absoluteEntropy w ≤
      A.P.ν + logCost A.P.ν α (A.P.ν-α) + tailMass A.P.ν + A.M w +
        2*A.dissipationScale w B := by
  have hl := (A.slice w).mean_weight
  have hmm : (A.slice w).mode = .plain := hw
  simp only [Slice.weight,hmm,Mode.w,one_mul,Slice.probability] at hl
  have hd := sub_pos.mpr (lt_min_iff.mp ha).1
  have hi := (le_div_iff₀' hd).mp (A.fractional_moment w B hp hw hα ha)
  have he := A.absolute_bound w B hp hα (lt_min_iff.mp ha).1 hd
  rw [← hl,log_one] at he
  linarith only [hi,he]

theorem weighted_young (hp : B.Polynomial) (hw : A.U.mode = .weighted) {α b ε T K t : ℝ}
    (hα : 0 < α) (ha : α < A.P.ν) (hb : 0 < b) (hε : 0 < ε) (hK : 0 < K)
    (ht : 0 < t) (ht' : t ≤ T) :
    let δ := ε/(K*T)
    let C := K*T*(A.P.ν + tailMass A.P.ν + logCost A.P.ν α (δ/2) +
      logCost 1 α (δ/2/2^α) + 1) + K^2/(4*ε)
    K*t*A.absoluteEntropy w ≤ ε*t^2*A.I w B + ε*(A.slice w).total α b + C*(1+A.M w) := by
  intro δ C
  have hT := ht.trans_le ht'
  have hd : 0 < δ := by unfold δ; positivity
  let L := A.P.ν + tailMass A.P.ν + logCost A.P.ν α (δ/2) + logCost 1 α (δ/2/2^α)
  have hL : 0 ≤ L := by
    have := A.P.positive
    have hh := tailMass_nonneg A.P.ν
    unfold L logCost
    positivity
  have hm := A.M_pos w
  have hg := (A.slice w).total_ge ((A.slice w).radial ha hb).1
  have hh : K*t*A.absoluteEntropy w ≤ K*t*A.dissipationScale w B +
      K*T*(L + A.M w + δ*(A.slice w).total α b) := by
    calc
      _ ≤ K*t*(A.dissipationScale w B + (L + A.M w + δ*(A.slice w).total α b)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold L
        linarith only [A.weighted_entropy w B hp hw hα ha hb hd]
      _ ≤ _ := by
        rw [mul_add]
        have := zero_le_one.trans hg
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht' hK.le) (by positivity))
  have hy := A.scale_young w B (mul_pos hε (sq_pos_of_pos ht)) (K*t)
  rw [show (K*t)^2/(4*(ε*t^2)) = K^2/(4*ε) by field_simp] at hy
  rw [mul_add (K*T),← mul_assoc (K*T) δ,show K*T*δ = ε by unfold δ; field_simp] at hh
  change _ ≤ _ + (K*T*(L+1)+K^2/(4*ε))*(1+A.M w)
  linarith only [hh,hy,mul_nonneg (mul_pos hK hT).le
    (add_nonneg zero_le_one (mul_nonneg hL hm.le))]

theorem plain_young (hp : B.Polynomial) (hw : A.U.mode = .plain) {α ε T t : ℝ} {m : ℕ}
    (hα : 0 < α) (ha : α < min A.P.ν (1/2)) (hε : 0 < ε)
    (ht : 0 < t) (ht' : t ≤ T) (hm : 2 ≤ m) :
    let L := A.P.ν + logCost A.P.ν α (A.P.ν-α) + tailMass A.P.ν
    let C := (m:ℝ)*T^(m-1)*(L+1) + (m:ℝ)^2*T^(m-2)/ε
    (m:ℝ)*t^(m-1)*A.absoluteEntropy w ≤ ε*t^m*A.I w B + C*(1+A.M w) := by
  intro L C
  have hL : 0 ≤ L := by
    have := A.P.positive
    have hh := tailMass_nonneg A.P.ν
    unfold L logCost
    positivity
  have hM := A.M_pos w
  have hT := ht.trans_le ht'
  have he : (m:ℝ)*t^(m-1)*A.absoluteEntropy w ≤
      (m:ℝ)*T^(m-1)*(L+A.M w) + 2*((m:ℝ)*t^(m-1))*A.dissipationScale w B := by
    calc
      _ ≤ (m:ℝ)*t^(m-1)*(L+A.M w+2*A.dissipationScale w B) :=
        mul_le_mul_of_nonneg_left (A.plain_entropy w B hp hw hα ha) (by positivity)
      _ ≤ _ := by
        rw [mul_add,← mul_assoc,mul_comm _ (2:ℝ)]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' _) (by positivity))
          (by positivity)) le_rfl
  have hy := A.scale_young w B (mul_pos hε (pow_pos ht m)) (2*((m:ℝ)*t^(m-1)))
  have hh : (2*((m:ℝ)*t^(m-1)))^2/(4*(ε*t^m)) = (m:ℝ)^2*t^(m-2)/ε := by
    have ht₂ : (t^(m-1))^2 = t^(m-2)*t^m := by rw [← pow_mul,← pow_add]; congr 1; omega
    rw [mul_pow,mul_pow,ht₂]
    field_simp
    ring
  rw [hh] at hy
  have hu := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.le ht' (m-2)) (sq_nonneg (m:ℝ))) hε.le)
    (by positivity : 0 ≤ 1+A.M w)
  unfold C
  linarith only [he,hy,hu,mul_nonneg (by positivity : 0 ≤ (m:ℝ)*T^(m-1))
    (add_nonneg zero_le_one (mul_nonneg hL hM.le))]

end Stage
end
end LSV.Calibration.CIR
