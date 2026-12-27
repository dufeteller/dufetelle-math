/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentConditionalReference
import DufetelleMath.MathematicalFinance.TangentHigherPhysicalContinuation

/-! The higher endpoint is invariant under conditional normalization of the reference. -/

open Set LSV MeasureTheory
open scoped NNReal ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

/-- Fibre normalization preserves joint continuity of the spatial jets. -/
theorem TangentHigherPrimitiveContinuity.conditionalReference {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    {s : ℕ} {d : P → TorusLSVData} (hd : TangentHigherPrimitiveContinuity s d) (hy : ∀ p, (d p).Ly = 1) :
    TangentHigherPrimitiveContinuity s (fun p => tangentConditionalReference (d p)) := by
  have hq : HigherSpatialJetContinuity s (fun p (z : ℝ × ℝ) => (d p).q z.1) := by
    have e : (fun p (z : ℝ × ℝ) => (d p).q z.1) = fun p => liftX (marginal 1 (d p).p) := by
      funext p z
      rw [TorusLSVData.q, hy p]
      rfl
    rw [e]
    exact hd.density.marginal 1
  exact ⟨hd.density.div hq (fun p z => ((d p).q_pos z.1).ne'), hd.variance, hd.correlation,
    hd.localVariance, hd.volatility, hd.drift⟩

/-- The higher closed spatial realization only depends on the action of
the two currents on smooth inputs. -/
theorem tangentHigherPhysicalSpatialOperator_eq_of_currents (s : ℕ)
    (d e : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (ex : e.Lx = 1) (ey : e.Ly = 1)
    (hprice : ∀ u : smoothPeriodicFunctions 1 1, tangentPriceCurrent d u.val = tangentPriceCurrent e u.val)
    (hfactor : ∀ u : smoothPeriodicFunctions 1 1, tangentFactorCurrent d u.val = tangentFactorCurrent e u.val) :
    tangentHigherPhysicalSpatialOperator s d hx hy = tangentHigherPhysicalSpatialOperator s e ex ey := by
  let A := tangentHigherPhysicalSpatialOperator s d hx hy
  let B := tangentHigherPhysicalSpatialOperator s e ex ey
  apply ContinuousLinearMap.ext
  intro u
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2)).induction_on u
    (isClosed_eq A.continuous B.continuous) fun v => ?_
  obtain ⟨w, hw, hAw⟩ := tangentHigherPhysicalSpatialOperator_on_smooth s d hx hy v
  obtain ⟨x, hx', hBx⟩ := tangentHigherPhysicalSpatialOperator_on_smooth s e ex ey v
  have eq : w = x := Subtype.ext (hw.trans (by rw [hprice v, hfactor v, hx']))
  exact (hAw.trans (congrArg (smoothPeriodicHigherSobolevLinearMap 1 1 s) eq)).trans hBx.symm

/-- The strong negative divergence operator is invariant when the
reference density is replaced by its conditional density. -/
theorem tangentHigherPhysicalSpatialOperator_conditionalReference (s : ℕ)
    (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) :
    tangentHigherPhysicalSpatialOperator s (tangentConditionalReference d) hx hy =
      tangentHigherPhysicalSpatialOperator s d hx hy :=
  tangentHigherPhysicalSpatialOperator_eq_of_currents s (tangentConditionalReference d) d hx hy hx hy
    (fun u => tangentConditionalReference_priceCurrent d u.val)
    (fun u => tangentConditionalReference_factorCurrent d u.val)

private theorem tangentHigherPhysicalSpatialOperator_congr_data (s : ℕ)
    {d e : TorusLSVData} (h : d = e) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (ex : e.Lx = 1) (ey : e.Ly = 1) :
    tangentHigherPhysicalSpatialOperator s d hx hy = tangentHigherPhysicalSpatialOperator s e ex ey := by
  subst e
  rfl

private abbrev Parameter := ↥(Icc (0 : ℝ) 1)
private abbrev endpoint : Parameter := ⟨1, right_mem_Icc.mpr zero_le_one⟩

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- At parameter one, normalizing the reference leaves the same operator
on the entire higher parabolic graph. -/
theorem interpolatedTangentHigherPhysicalOperator_one_conditionalReference {T : ℝ}
    (hT : 0 ≤ T) (s : ℕ) (d : ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d) :
    interpolatedTangentHigherPhysicalOperator hT s (fun t => tangentConditionalReference (d t))
        hx hy (hd.conditionalReference hy) endpoint =
      interpolatedTangentHigherPhysicalOperator hT s d hx hy hd endpoint := by
  let I := ↥(Icc 0 T)
  let e (t : I) := tangentConditionalReference (d t)
  let dθ (p : Parameter × I) := interpolateTangentReference p.1 (d p.2)
  let eθ (p : Parameter × I) := interpolateTangentReference p.1 (e p.2)
  let x (p : Parameter × I) := hx p.2
  let y (p : Parameter × I) := hy p.2
  have hdθ : TangentHigherPrimitiveContinuity (s + 2) dθ := hd.interpolate
  have heθ : TangentHigherPrimitiveContinuity (s + 2) eθ := (hd.conditionalReference hy).interpolate
  let A := tangentHigherPhysicalTimePath hT s eθ x y heθ endpoint
  let B := tangentHigherPhysicalTimePath hT s dθ x y hdθ endpoint
  have same : A = B := by
    ext1 t
    let τ := Analysis.clampTimeInterval hT t
    have ha := tangentHigherPhysicalTimePath_apply hT s eθ x y heθ endpoint t
    have hb := tangentHigherPhysicalTimePath_apply hT s dθ x y hdθ endpoint t
    have ee : eθ (endpoint,τ) = e τ := interpolateTangentReference_one (e τ)
    have ed : dθ (endpoint,τ) = d τ := interpolateTangentReference_one (d τ)
    exact ha.trans ((tangentHigherPhysicalSpatialOperator_congr_data s ee (x _) (y _) (hx τ) (hy τ)).trans
      ((tangentHigherPhysicalSpatialOperator_conditionalReference s (d τ) (hx τ) (hy τ)).trans
        ((tangentHigherPhysicalSpatialOperator_congr_data s ed (x _) (y _) (hx τ) (hy τ)).symm.trans hb.symm)))
  exact congrArg (periodicHigherTimeOperatorPath 1 1 T s) same


private theorem endpoint_transfer {G W : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : ↥(Icc (0 : ℝ) 1) → G →L[ℝ] W) (A : G →L[ℝ] W) (same : F endpoint = A)
    (bounds : ∃ C : ℝ≥0, (∀ θ u, ‖u‖ ≤ (C : ℝ) * ‖F θ u‖) ∧
      ∀ θ, (F θ).IsInvertible ∧ ‖(F θ).inverse‖ ≤ (C : ℝ)) :
    A.IsInvertible ∧ ∃ C : ℝ≥0, ‖A.inverse‖ ≤ (C : ℝ) ∧ ∀ u, ‖u‖ ≤ (C : ℝ) * ‖A u‖ := by
  subst A
  exact bounds.elim fun C ⟨lower, inv⟩ => ⟨(inv endpoint).1, C, (inv endpoint).2, lower endpoint⟩

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The higher physical endpoint has a bounded inverse using a bound on
the time derivative of the conditional density. The path used here
interpolates the normalized reference and has the same endpoint operator. -/
theorem exists_interpolatedTangentHigherPhysicalOperator_endpoint_inverse_bound {T : ℝ}
    (hT : 0 ≤ T) (s : ℕ) (d : ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d)
    {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t z, |(d t).rho z| ≤ ρmax)
    (π πdot : ℝ → ℝ × ℝ → ℝ)
    (hπ : ∀ (t : ↥(Icc 0 T)) z, π t.val z = (d t).p z / (d t).q z.1)
    {π₀ B : ℝ} (h₀ : 0 < π₀) (hlow : ∀ t ∈ Icc 0 T, ∀ z, π₀ ≤ π t z)
    (hπt : ∀ t ∈ Icc 0 T, ∀ z, HasDerivAt (fun s => π s z) (πdot t z) t ∧ |πdot t z| ≤ B) :
    let A := interpolatedTangentHigherPhysicalOperator hT s d hx hy hd endpoint
    A.IsInvertible ∧ ∃ C : ℝ≥0, ‖A.inverse‖ ≤ (C : ℝ) ∧
      ∀ u : periodicHigherEnergyGraph 1 1 T s, ‖u‖ ≤ (C : ℝ) * ‖A u‖ := by
  let I := ↥(Icc 0 T)
  let e (t : I) := tangentConditionalReference (d t)
  let he : TangentHigherPrimitiveContinuity (s + 2) e := hd.conditionalReference hy
  let F := interpolatedTangentHigherPhysicalOperator hT s e hx hy he
  let A := interpolatedTangentHigherPhysicalOperator hT s d hx hy hd endpoint
  let q (_ _ : ℝ) := (1 : ℝ)
  let dq (_ _ : ℝ) := (0 : ℝ)
  have eq (t : I) (x : ℝ) : q t.val x = (e t).q x := (tangentConditionalReference_q (d t) x).symm
  have ep (t : I) (z : ℝ × ℝ) : π t.val z = (e t).p z := hπ t z
  have qlow (t : ℝ) (_ : t ∈ Icc 0 T) (x : ℝ) : 1 ≤ q t x := le_rfl
  have hq (t : ℝ) (_ : t ∈ Icc 0 T) (x : ℝ) :
      HasDerivAt (fun r => q r x) (dq t x) t ∧ |dq t x| ≤ 0 :=
    ⟨hasDerivAt_const t 1, by simp only [dq, abs_zero, le_refl]⟩
  have same : F endpoint = A :=
    interpolatedTangentHigherPhysicalOperator_one_conditionalReference hT s d hx hy hd
  let G := periodicHigherEnergyGraph 1 1 T s
  let W := Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))
  refine @endpoint_transfer G W
    (inferInstanceAs (NormedAddCommGroup G)) (inferInstanceAs (NormedSpace ℝ G))
    (inferInstanceAs (NormedAddCommGroup W)) (inferInstanceAs (NormedSpace ℝ W)) F A same ?_
  exact exists_interpolatedTangentHigherPhysicalOperator_inverse_bound_of_primitive_derivatives
    hT s e hx hy he hρmax hρ q dq π πdot eq ep (q₀ := 1) (p₀ := π₀) (Bq := 0) (Bp := B)
    zero_lt_one h₀ qlow hlow hq hπt

end

end DufetelleMath.MathematicalFinance
