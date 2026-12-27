/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceReaction

/-!
# Remove the signed price contribution and recenter the correlation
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

open LSV.Interval (PriceDensity SectionDerivative)
variable (D : Market) {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity D.T Q)
  (m : ℕ) (v : ι → ℝ) (s : D.Time)

def centralRate (x : ℝ) :=
  let t := D.temp m s
  (m:ℝ)*s.val^(m-1)*A.entropy (t,v,x) + A.net D m (s,v,x) + s.val^m *
    (A.transfer D q t v s x - A.correctedPrice D t v s x)

theorem centralRate_integral (hw : A.U.mode = .plain) {K : ℝ≥0} (hr : D.Spatial K)
    (hq : SectionDerivative univ (fun x => q.q (s,x)) (fun x => q.q (s,x)*q.score (s,x)))
    (hi : Integrable (fun x => q.score (s,x)^2) (Q s : Measure ℝ))
    {f : ℝ → ℝ} (hf : A.Reaction D (D.temp m s) v s (Q s) f) :
    Integrable (A.centralRate D q m v s) (Q s : Measure ℝ) ∧
    (∫ x, A.centralRate D q m v s x ∂(Q s : Measure ℝ)) =
      A.meanRate D (Q := Q) v s m - s.val^m*(∫ x, f x ∂(Q s : Measure ℝ)) := by
  obtain ⟨hl,he⟩ := A.transfer_integral D q (D.temp m s) v s hw hr hq hi
  have hh := (A.total_entropy_integrable (Q s) (D.temp m s) v).const_mul ((m:ℝ)*s.val^(m-1))
  have hn := (A.average_net D m (Q s) s v).1
  have hj : Integrable (fun x => A.transfer D q (D.temp m s) v s x -
      A.correctedPrice D (D.temp m s) v s x) (Q s : Measure ℝ) := hl.sub hf.1
  refine ⟨(hh.add hn).add (hj.const_mul _),?_⟩
  unfold centralRate
  rw [integral_add (hh.fun_add hn) (hj.const_mul _),integral_add hh hn,
    integral_const_mul,integral_const_mul,integral_sub hl hf.1,he,hf.2.2,zero_sub,mul_neg,
    ← sub_eq_add_neg]
  rfl

variable (B : Barrier A.P A.U)

def plainFisher (w : Inputs ι) := A.X w + A.I w B

theorem plainFisher_nonneg (w : Inputs ι) : 0 ≤ A.plainFisher B w :=
  add_nonneg (A.X_nonneg _) (A.I_nonneg _ _)

def centralWork (x : ℝ) :=
  let w : Inputs ι := (D.temp m s,v,x)
  (-D.a (s,x))/2*A.X w - A.P.σ^2/2*A.I w B + A.P.κ*A.P.ν -
    A.mixedCoefficient D m (s,v,x)*A.cross w B + A.mixedAfter D q w.1 v s x

theorem centralRate_eq (hp : B.Polynomial) (hw : A.U.mode = .plain) (x : ℝ) :
    let w : Inputs ι := (D.temp m s,v,x)
    A.centralRate D q m v s x = (m:ℝ)*s.val^(m-1)*A.entropy w +
      s.val^m*A.centralWork D q m v s B x + A.vertical B w := by
  intro w
  unfold centralRate
  rw [(A.production_eq D m B (s,v,x)).2,A.plain_production D m B (s,v,x) hp hw]
  dsimp only [centralWork,correctedPrice,transfer,mixedBefore,mixedCoefficient,w,point,Market.temp]
  ring

end Stage

end
end LSV.Calibration.CIR
