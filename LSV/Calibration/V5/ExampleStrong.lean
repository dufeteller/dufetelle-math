/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.OpenComparison
import LSV.Calibration.V5.Theorem
import LSV.Calibration.V5.ExampleInitial

/-!
# Strong existence in Remark 2 with the original nonsmooth price target
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

namespace Logarithmic

variable {T : ℝ} (hT : 0 < T)

theorem rho_square (y : ℝ) : 0 < 1-rho y^2 := by
  nlinarith [(rho_bounds y).1,(rho_bounds y).2]

theorem local_bounds : LocalFactorBounds (data hT) := by
  have hd : ContDiff ℝ 1 D := by
    unfold D
    fun_prop (disch := intros; positivity)
  have hp (x : ℝ) : 0 < D x := zero_lt_one.trans_le (D_lower x)
  have hr : ContDiff ℝ 1 rho := by
    exact contDiff_const.sub ((hd.sqrt fun y => (hp y).ne').inv fun y =>
      (Real.sqrt_pos.mpr (hp y)).ne')
  let c (y : ℝ) := √(1-rho y^2)
  have hc : ContDiff ℝ 1 c := by
    unfold c
    fun_prop (disch := intro y; exact (rho_square y).ne')
  intro K hk hsub
  have hy {y : ℝ} (h : y ∈ K) : 0 < y := hsub h
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn (f := fun y : ℝ => 2/y)
    (continuousOn_const.div continuousOn_id (fun _ h => (hy h).ne'))
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    (hr.locallyLipschitz.locallyLipschitzOn)
  obtain ⟨M,hM⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    (hc.locallyLipschitz.locallyLipschitzOn)
  refine ⟨|A|+1,(L:ℝ)^2+(M:ℝ)^2,by positivity,by positivity,?_⟩
  intro t _
  have he (z : ℝ × ℝ) (hz : z.2 ∈ K) : (data hT).factorRho (t,z) = rho z.2 := by
    simp only [Data.factorRho,Data.anchored,show z.2 ∈ (data hT).I from hsub hz,ite_true]
    rfl
  constructor
  · intro z hz
    change |2/z.2| ≤ _ ∧ |1*(data hT).factorRho (t,z)| ≤ _ ∧
      |1*√(1-(data hT).factorRho (t,z)^2)| ≤ _
    rw [he z hz,one_mul,one_mul,abs_of_nonneg (rho_bounds _).1,abs_of_nonneg (sqrt_nonneg _)]
    refine ⟨(hA _ hz).trans ((le_abs_self A).trans (by linarith)),?_,?_⟩
    · linarith [(rho_bounds z.2).2,abs_nonneg A]
    · apply le_trans _ (show (1:ℝ) ≤ |A|+1 by linarith [abs_nonneg A])
      exact sqrt_le_iff.mpr ⟨one_pos.le,by linarith [sq_nonneg (rho z.2)]⟩
  intro x y hx hy'
  change 2*(x.2-y.2)*(2/x.2-2/y.2) +
    ((1*(data hT).factorRho (t,x)-1*(data hT).factorRho (t,y))^2 +
    (1*√(1-(data hT).factorRho (t,x)^2)-1*√(1-(data hT).factorRho (t,y)^2))^2) ≤ _
  simp only [he x hx,he y hy',one_mul]
  have hdiff (f : ℝ → ℝ) {a : ℝ≥0} (ha : LipschitzOnWith a f K) :
      (f x.2-f y.2)^2 ≤ (a:ℝ)^2*(x.2-y.2)^2 := by
    have hl := ha.dist_le_mul x.2 hx y.2 hy'
    rw [Real.dist_eq,Real.dist_eq] at hl
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [add_mul]
  apply add_le_of_nonpos_of_le _ (add_le_add (hdiff rho hL) (hdiff c hM))
  have h1 := hy hx
  have h2 := hy hy'
  field_simp
  nlinarith [sq_nonneg (x.2-y.2)]

theorem strong.{u} :
    ∃ S : Solution (target hT) (bounds hT) initialLaw ((target hT).prices initialLaw),
      Selected S ∧ S.Calibrated ∧ StronglyRealizable.{u} S :=
  strong_existence (target hT) (bounds hT) (initial hT) (admissible_scale hT _)
    (fun _ _ _ _ _ => ⟨rfl,rfl,rfl⟩) (local_bounds hT).unique

end Logarithmic

end
end LSV.Calibration.V5
