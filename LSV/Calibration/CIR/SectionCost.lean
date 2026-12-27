/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Extraction

/-!
# Price integrability of the separate Fisher energies at fixed rank
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

def Market.independent (D : Market) : Market where
  T := D.T
  pos := D.pos
  a := D.a
  H := D.H
  ρ := fun _ => 0
  measurable := measurable_const
  cap := 0
  strict := zero_lt_one
  bound := fun _ _ _ => by simp

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (D : Market)
  (Q : ProbabilityMeasure ℝ) (m : ℕ) (v : ι → ℝ) (s : D.Time) (B : Barrier A.P A.U)

theorem factorWork_integrable (hp : B.Polynomial) :
    Integrable (fun x => A.factorWork (D.temp m s,v,x) B) (Q : Measure ℝ) := by
  have hp' : Integrable (fun x => A.pricePart (D.temp m s) v (D.a (s,x)) x)
      (Q : Measure ℝ) := A.pricePart_integrable _ v (D.target A.P) _ s.2
  have hi := (A.average_production D.independent m B Q s v).1
  refine (hi.sub hp').congr (ae_of_all _ fun x => ?_)
  rw [Pi.sub_apply,A.production_split D.independent m B _ hp]
  change A.pricePart (D.temp m s) v (D.a (s,x)) x + A.factorWork (D.temp m s,v,x) B +
    0*A.P.σ*_ * _ - _ = _
  ring

variable (t : Ioi (0:ℝ))

theorem priceSquares_integrable :
    Integrable (fun x => deriv (A.current t v) x - A.bend t v x) (Q : Measure ℝ) := by
  have hc := (A.current_smooth t v).continuous_deriv le_rfl
  have hk := (A.current_compact t v).deriv
  exact (hc.integrable_of_hasCompactSupport hk).sub
    ((A.bend_continuous t v).integrable_of_hasCompactSupport (A.bend_compact t v))

theorem X_extra_integrable (hw : A.U.mode = .weighted) :
    Integrable (fun x => A.X (t,v,x)+A.extra (t,v,x)) (Q : Measure ℝ) := by
  refine (A.priceSquares_integrable Q v t).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [A.current_derivative t v hw,A.X_weighted _ hw,A.Z_weighted _ hw]
  ring

theorem X_plain_integrable (hw : A.U.mode = .plain) :
    Integrable (fun x => A.X (t,v,x)) (Q : Measure ℝ) := by
  refine (A.priceSquares_integrable Q v t).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [A.current_plain_derivative t v hw,A.X_plain _ hw,add_sub_cancel_left]

theorem I_plain_integrable (hp : B.Polynomial) (hw : A.U.mode = .plain) :
    Integrable (fun x => A.I (D.temp m s,v,x) B) (Q : Measure ℝ) := by
  have hi := A.factorWork_integrable D Q m v s B hp
  refine (((integrable_const (A.P.κ*A.P.ν)).sub hi).div_const (A.P.σ^2/2)).congr
    (ae_of_all _ fun x => ?_)
  have := A.P.hs
  dsimp only [Pi.sub_apply]
  rw [A.plain_factor _ B hp hw,div_eq_iff (by positivity)]
  ring

theorem I_weighted_integrable (hp : B.Polynomial) (hw : A.U.mode = .weighted)
    {α b : ℝ} (hα : 0 < α) (ha : α < A.P.ν) (hb : 0 < b) :
    Integrable (fun x => A.I (D.temp m s,v,x) B) (Q : Measure ℝ) := by
  let δ := A.P.σ^2/4
  let K := A.P.factorConstant
  have hd : 0 < δ := by have := A.P.hs; unfold δ; positivity
  have hk : 0 < K := A.P.factorConstant_pos
  let γ := δ/(K*1)
  let C := K*1*(A.P.ν + tailMass A.P.ν + logCost A.P.ν α (γ/2) +
      logCost 1 α (γ/2/2^α) + 1) + K^2/(4*δ)
  have ih := A.factorWork_integrable D Q m v s B hp
  have iu := (integrable_const 1).fun_add (A.mean_cost Q (D.temp m s) v).1
  have ir := (A.radial_integrable ha hb Q (D.temp m s) v).const_mul δ
  have mg : Measurable (fun x => A.I (D.temp m s,v,x) B) :=
    (A.measurable_I B hp).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine (integrate_loss Q (a := K) (b := C) (d := 1) hd ih iu ir mg
    (fun x => A.I_nonneg _ _) (fun x => ?_)).1
  let w : Inputs ι := (D.temp m s,v,x)
  have h₁ : K*1*A.absoluteEntropy w ≤
      δ*1^2*A.I w B + δ*(A.slice w).total α b + C*(1+A.M w) :=
    A.weighted_young w B hp hw hα ha hb hd hk one_pos le_rfl
  have h₂ : A.factorWork w B ≤ -(A.P.σ^2/2)*A.I w B + K*(A.absoluteEntropy w+1) :=
    A.factor_bound w B hp
  change A.factorWork w B + δ*A.I w B ≤ K + C*(1+A.M w) + δ*(A.slice w).total α b/1
  unfold δ at h₁ ⊢
  linarith only [h₁,h₂]

end Stage
end
end LSV.Calibration.CIR
