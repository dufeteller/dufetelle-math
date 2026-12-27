/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MorreyScalar

/-!
# Uniform Hölder increments in a smaller price rectangle
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

variable (H : Elliptic f T)


include H in
theorem uniform_modulus (ht : 0 < T) (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ C > 0, ∀ {g : Field} (G : Elliptic g T), H.SameBounds G →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ} {q : Field} {z : Pt} {r B : ℝ},
      PriceEquation g T Q → (∀ t ∈ Ioc 0 T, SliceLaw (Q t) (fun y => q (t,y))) →
      (∀ t ∈ Ioc 0 T, Continuous (fun y => q (t,y))) →
      0 < r → z.1-r^2 > 0 → z.1 ≤ T → 0 < B →
      (∀ t ∈ Icc (z.1-r^2) z.1, ∀ x, |x-z.2| ≤ 2*r → q (t,x) ≤ B) →
      ∀ y, |z.2-y| ≤ r/8 → |q (z.1,y)-q z| ≤ C*B*(|z.2-y|/r)^s := by
  have htau : max (1/2) s ∈ Ico (1/2:ℝ) 1 :=
    ⟨le_max_left _ _,max_lt (by norm_num) hs.2⟩
  obtain ⟨C,hC,h⟩ := interior (half_pos H.positive) (H.hi/2) ((H.K:ℝ)*√T) htau
  have hf := zero_lt_one.trans_le (H.factor_one ht.le)
  refine ⟨C*H.factor,by positivity,?_⟩
  intro g G heq Q q z r B hQ hl hc hr hz hu hb hh y hy
  let x := (y-z.2)/r
  have hx : |x| = |z.2-y|/r := by rw [abs_div,abs_of_pos hr,abs_sub_comm]
  have hx' : x ∈ space (1/8) := by
    apply abs_le.mp
    rw [hx,div_le_iff₀ hr]
    linarith
  have ht' : z.1 ∈ Ioc 0 T := ⟨by nlinarith,hu⟩
  have hi (y : ℝ) := density_limit (hl _ ht') (hc _ ht') y
  apply le_of_tendsto ((hi y).sub (hi z.2)).abs
  filter_upwards [mesh_limit.eventually (gt_mem_nhds hr)] with n hn
  obtain ⟨U,A,hg,hU⟩ := G.flow_control hQ hl (mesh_pos n) hn.le hr hz hu hb hh
  have hf' : G.factor = H.factor := by unfold Elliptic.factor Elliptic.fee; rw [heq.2.1,heq.2.2]
  rw [heq.1,heq.2.1,heq.2.2,hf'] at hU
  have he := h hU (mul_pos hb hf) x hx' 0 (by norm_num [space])
  rw [← height_difference Q (mesh_pos n) hg x 0,sub_zero,hx,mul_zero,add_zero,
    show z.2+r*x = y by unfold x; field_simp; ring] at he
  rw [mul_right_comm C H.factor B,mul_assoc C B]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact rpow_le_rpow_of_exponent_ge' (by positivity) ((div_le_iff₀ hr).mpr (by linarith))
    hs.1.le (le_max_right _ _)

include H in
theorem modulus (ht : 0 < T) (hs : s ∈ Ico (1/2:ℝ) 1) :
    ∃ C > 0, ∀ {Q : ℝ → ProbabilityMeasure ℝ} {q : Field} {z : Pt} {r B : ℝ},
      PriceEquation f T Q → (∀ t ∈ Ioc 0 T, SliceLaw (Q t) (fun y => q (t,y))) →
      (∀ t ∈ Ioc 0 T, Continuous (fun y => q (t,y))) →
      0 < r → z.1-r^2 > 0 → z.1 ≤ T → 0 < B →
      (∀ t ∈ Icc (z.1-r^2) z.1, ∀ x, |x-z.2| ≤ 2*r → q (t,x) ≤ B) →
      ∀ y, |z.2-y| ≤ r/8 → |q (z.1,y)-q z| ≤ C*B*(|z.2-y|/r)^s := by
  obtain ⟨C,hc,h⟩ := uniform_modulus H ht (s := s) ⟨by linarith [hs.1],hs.2⟩
  exact ⟨C,hc,h H ⟨rfl,rfl,rfl⟩⟩

def Local (q : Field) (z : Pt) (s r B C : ℝ) :=
  ∀ w ∈ rect z r, ∀ y, |w.2-y| ≤ r/8 →
    q (w.1,y) ≤ B ∧ |q (w.1,y)-q w| ≤ C*B*(|w.2-y|/r)^s

include H in
theorem uniform_local_modulus (ht : 0 < T) (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ C > 0, ∀ {g : Field} (G : Elliptic g T), H.SameBounds G →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ} {q : Field} {z : Pt} {r B : ℝ},
      PriceEquation g T Q → (∀ t ∈ Ioc 0 T, SliceLaw (Q t) (fun y => q (t,y))) →
      (∀ t ∈ Ioc 0 T, Continuous (fun y => q (t,y))) →
      0 < r → z.1-(2*r)^2 > 0 → z.1 ≤ T → 0 < B →
      (∀ w ∈ V5.slab z (2*r), q w ≤ B) → Local q z s r B C := by
  obtain ⟨C,hc,h⟩ := uniform_modulus H ht hs
  refine ⟨C,hc,?_⟩
  intro g G heq Q q z r B hQ hl hg hr hz hu hb hh w hw y hy
  have hm (t : ℝ) (ht : t ∈ Icc (w.1-r^2) w.1) (x : ℝ) (hx : |x-w.2| ≤ 2*r) :
      q (t,x) ≤ B := by
    apply hh
    exact ⟨⟨by dsimp; nlinarith [ht.1,hw.1.1],ht.2.trans hw.1.2⟩,
      by dsimp; linarith [(abs_le.mp hx).1,hw.2.1],by dsimp; linarith [(abs_le.mp hx).2,hw.2.2]⟩
  exact ⟨hm w.1 ⟨sub_le_self _ (sq_nonneg _),le_rfl⟩ y
    (by rw [abs_sub_comm]; linarith),h G heq (z := w) hQ hl hg hr
      (by nlinarith [hw.1.1]) (hw.1.2.trans hu) hb hm y hy⟩

include H in
theorem local_modulus (ht : 0 < T) (hs : s ∈ Ico (1/2:ℝ) 1) :
    ∃ C > 0, ∀ {Q : ℝ → ProbabilityMeasure ℝ} {q : Field} {z : Pt} {r B : ℝ},
      PriceEquation f T Q → (∀ t ∈ Ioc 0 T, SliceLaw (Q t) (fun y => q (t,y))) →
      (∀ t ∈ Ioc 0 T, Continuous (fun y => q (t,y))) →
      0 < r → z.1-(2*r)^2 > 0 → z.1 ≤ T → 0 < B →
      (∀ w ∈ V5.slab z (2*r), q w ≤ B) → Local q z s r B C := by
  obtain ⟨C,hc,h⟩ := uniform_local_modulus H ht (s := s) ⟨by linarith [hs.1],hs.2⟩
  exact ⟨C,hc,h H ⟨rfl,rfl,rfl⟩⟩

end Morrey

end
end LSV.Calibration.CIR
