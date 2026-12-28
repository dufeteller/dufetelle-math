/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicTangentBochner

/-! Realization of the smooth physical reference in the periodic algebra and
identification of the renormalized state derivative with its parabolic tangent. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped Ring

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

local notation "H" => periodicSobolevHn 1 1
private abbrev Z := PeriodicSobolevTimeAlgebra hT s
private abbrev Time (T : ℝ) := ↥(Icc 0 T)
private abbrev Plane := ℝ × ℝ

set_option maxHeartbeats 1300000 in
/-- A family with jointly continuous periodic jets determines an element
of the time algebra. -/
noncomputable def periodicTimeAlgebraOfSmoothFamily
    (f : Time T → Plane → ℝ) (hf : HigherSpatialJetContinuity (s+2) f)
    (hp : ∀ t, PeriodicXY (f t) 1 1) : Z (hT := hT) (s := s) := by
  let g (t : Time T) : smoothPeriodicFunctions 1 1 := ⟨f t, hf.smooth t, hp t⟩
  let gt : C(Time T, H (s+2)) := ⟨fun t => smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) (g t),
    continuous_smoothPeriodicJet_of_joint_derivatives (s+2) g (fun i =>
      (hf.continuous_mixed i.val.1.val i.val.2.val i.prop).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))⟩
  exact periodicContinuousDataToTimeAlgebra hT s gt

set_option maxHeartbeats 1300000 in
/-- Evaluation of the encoded reference recovers the scalar field. -/
theorem eval_periodicTimeAlgebraOfSmoothFamily
    (f : Time T → Plane → ℝ) (hf : HigherSpatialJetContinuity (s+2) f)
    (hp : ∀ t, PeriodicXY (f t) 1 1) (tx : Time T × PeriodicUnitCell) :
    PeriodicSobolevTimeAlgebra.evalAlgHom tx (periodicTimeAlgebraOfSmoothFamily (hT := hT) f hf hp) =
      f tx.1 tx.2.val := by
  let g (t : Time T) : smoothPeriodicFunctions 1 1 := ⟨f t, hf.smooth t, hp t⟩
  unfold periodicTimeAlgebraOfSmoothFamily
  exact eval_periodicContinuousDataToTimeAlgebra_smooth (hT := hT) (s := s) _ g (fun _ => rfl) tx

set_option maxHeartbeats 1500000 in
/-- A time-algebra element with an everywhere nonzero smooth periodic
representative is a unit if its representative has jointly continuous jets. -/
theorem isUnit_of_eval_eq_nonzero_smoothFamily
    (u : Z (hT := hT) (s := s))
    (f : Time T → Plane → ℝ) (hf : HigherSpatialJetContinuity (s+2) f)
    (hp : ∀ t, PeriodicXY (f t) 1 1) (h0 : ∀ t x, f t x ≠ 0)
    (he : ∀ tx : Time T × PeriodicUnitCell,
      PeriodicSobolevTimeAlgebra.evalAlgHom tx u = f tx.1 tx.2.val) : IsUnit u := by
  have hn : HigherSpatialJetContinuity (s+2) (fun (t : Time T) (x : Plane) => (1 : ℝ) / f t x) :=
    (HigherSpatialJetContinuity.const (fun _ : Time T => (1 : ℝ)) continuous_const).div hf h0
  have hper (t : Time T) : PeriodicXY (fun x => (1 : ℝ) / f t x) 1 1 := (hp t).map (fun r => 1/r)
  let v : Z (hT := hT) (s := s) := periodicTimeAlgebraOfSmoothFamily _ hn hper
  have heq : u*v = 1 := by
    apply PeriodicSobolevTimeAlgebra.ext_eval
    intro tx
    have hv : PeriodicSobolevTimeAlgebra.evalAlgHom tx v = 1 / f tx.1 tx.2.val :=
      eval_periodicTimeAlgebraOfSmoothFamily (hT := hT) _ hn hper tx
    rw [map_mul, map_one, he, hv, one_div, mul_inv_cancel₀ (h0 _ _)]
  exact ⟨⟨u, v, heq, (mul_comm v u).trans heq⟩, rfl⟩

set_option maxHeartbeats 1300000 in
private theorem eval_periodic_fibre_marginals
    (v p : Z (hT := hT) (s := s)) (d : TorusLSVData) (hy : d.Ly = 1) (t : Time T)
    (hp : ∀ z : PeriodicUnitCell, PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) p = d.p z.val)
    (hv : ∀ z : PeriodicUnitCell, PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) v = d.V z.val)
    (z : PeriodicUnitCell) :
    PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) (periodicPriceFibreAverage p) = d.q z.val.1 ∧
      PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) (periodicPriceFibreAverage (v*p)) = d.r z.val.1 := by
  have hh (y : ℝ) (hy : y ∈ Icc 0 1) : (periodicPriceFibreSlice z y).val = (z.val.1,y) := by
    change (z.val.1, max 0 (min y 1)) = _
    rw [min_eq_left hy.2, max_eq_right hy.1]
  constructor
  · rw [eval_periodicPriceFibreAverage, TorusLSVData.q, hy]
    exact setIntegral_congr_fun measurableSet_Icc fun y h => (hp _).trans (congrArg d.p (hh y h))
  · rw [eval_periodicPriceFibreAverage, TorusLSVData.r, hy]
    apply setIntegral_congr_fun measurableSet_Icc fun y h => ?_
    change PeriodicSobolevTimeAlgebra.evalAlgHom (t, periodicPriceFibreSlice z y) (v*p) = _
    rw [map_mul, hv, hp, hh y h]

set_option maxHeartbeats 1350000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- Agreement of the primitive values and the positive reference square
root identifies the six coefficients of the periodic source derivative. -/
theorem eval_periodicSourceTangentCoefficients_physical
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s)) (d : TorusLSVData)
    (hx : d.Lx = 1) (hy : d.Ly = 1) (t : Time T)
    (hq : IsUnit (periodicPriceFibreAverage p)) (hA : IsUnit (periodicPriceFibreAverage (v*p)))
    (ha : ∀ z : PeriodicUnitCell, PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) a = d.a z.val.1)
    (hp : ∀ z : PeriodicUnitCell, PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) p = d.p z.val)
    (hv : ∀ z : PeriodicUnitCell, PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) v = d.V z.val)
    (hρ : ∀ z : PeriodicUnitCell, PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) ρ = d.rho z.val)
    (hη : ∀ z : PeriodicUnitCell, PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) η = d.eta z.val.2)
    (hb : ∀ z : PeriodicUnitCell, PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) b = d.b z.val.2)
    (hs : ∀ z : PeriodicUnitCell, PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) sqrtc = Real.sqrt (d.aw z.val))
    (i : Fin 6) (z : PeriodicUnitCell) :
    let w := (![periodicPhysicalPriceCoefficient a v p, p,
        v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ,
        ρ * η * sqrtc, η^2, b] : Fin 6 → Z (hT := hT) (s := s)) i
    PeriodicSobolevTimeAlgebra.evalAlgHom (t,z) w =
      (tangentHigherSmoothCoefficients d hx hy i).val z.val := by
  let ev := PeriodicSobolevTimeAlgebra.evalAlgHom (hT := hT) (s := s) (t,z)
  have ⟨eq, er⟩ := eval_periodic_fibre_marginals v p d hy t hp hv z
  have iq : ev (periodicPriceFibreAverage p)⁻¹ʳ = (d.q z.val.1)⁻¹ :=
    (PeriodicSobolevTimeAlgebra.eval_inverse_of_isUnit (t,z) _ hq).trans (congrArg Inv.inv eq)
  have iA : ev (periodicPriceFibreAverage (v*p))⁻¹ʳ = (d.r z.val.1)⁻¹ :=
    (PeriodicSobolevTimeAlgebra.eval_inverse_of_isUnit (t,z) _ hA).trans (congrArg Inv.inv er)
  fin_cases i
  · change ev (periodicPhysicalPriceCoefficient a v p) = d.aw z.val
    unfold periodicPhysicalPriceCoefficient
    simp only [map_mul, show ev a = _ from ha z, show ev v = _ from hv z, show ev (periodicPriceFibreAverage p) = _ from eq, iA]
    unfold TorusLSVData.aw TorusLSVData.w TorusLSVData.M
    field_simp [(d.q_pos z.val.1).ne', (d.r_pos z.val.1).ne']
  · exact hp z
  · change ev (v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ) =
      tangentMomentKernel d.Ly d.p d.V z.val
    simp only [map_sub, map_mul, show ev v = _ from hv z, iq, iA]
    change d.V z.val * (d.r z.val.1)⁻¹ - (d.q z.val.1)⁻¹ =
      (d.V z.val / (d.r z.val.1 / d.q z.val.1) - 1) / d.q z.val.1
    field_simp [(d.q_pos z.val.1).ne', (d.r_pos z.val.1).ne']
  · change ev (ρ * η * sqrtc) = tangentMixedMultiplier d z.val
    simp only [map_mul, show ev ρ = _ from hρ z, show ev η = _ from hη z, show ev sqrtc = _ from hs z,
      tangentMixedMultiplier]
    ring
  · change ev (η^2) = d.eta z.val.2 ^ 2
    rw [map_pow, show ev η = _ from hη z]
  · exact hb z


set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Each smooth unit-periodic physical reference with jointly continuous
primitive jets has time-algebra data, units for the four positive reference
divisors and the physical representatives of all six tangent coefficients. -/
theorem exists_periodicPhysicalReferenceTimeAlgebra
    (d : Time T → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d) :
    ∃ a v p ρ η b sqrtc : Z (hT := hT) (s := s),
      (∀ tx : Time T × PeriodicUnitCell,
        let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
        let g := d tx.1
        let z := tx.2.val
        ev a = g.a z.1 ∧ ev v = g.V z ∧ ev p = g.p z ∧ ev ρ = g.rho z ∧
          ev η = g.eta z.2 ∧ ev b = g.b z.2) ∧
      IsUnit a ∧ IsUnit v ∧ IsUnit (periodicPriceFibreAverage p) ∧
        IsUnit (periodicPriceFibreAverage (v*p)) ∧
        sqrtc^2 = periodicPhysicalPriceCoefficient a v p ∧
        (∀ tx : Time T × PeriodicUnitCell, 0 < PeriodicSobolevTimeAlgebra.evalAlgHom tx sqrtc) ∧
        (∀ i (tx : Time T × PeriodicUnitCell),
          let w := (![periodicPhysicalPriceCoefficient a v p, p,
            v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ,
            ρ * η * sqrtc, η^2, b] : Fin 6 → Z (hT := hT) (s := s)) i
          PeriodicSobolevTimeAlgebra.evalAlgHom tx w =
            (tangentHigherSmoothCoefficients (d tx.1) (hx tx.1) (hy tx.1) i).val tx.2.val) := by
  let a₀ (t : Time T) (z : Plane) := (d t).a z.1
  let v₀ (t : Time T) := (d t).V
  let p₀ (t : Time T) := (d t).p
  let ρ₀ (t : Time T) := (d t).rho
  let η₀ (t : Time T) (z : Plane) := (d t).eta z.2
  let b₀ (t : Time T) (z : Plane) := (d t).b z.2
  let q₀ (t : Time T) (z : Plane) := (d t).q z.1
  let r₀ (t : Time T) (z : Plane) := (d t).r z.1
  let s₀ (t : Time T) (z : Plane) := Real.sqrt ((d t).aw z)
  have aq (t : Time T) : PeriodicXY (a₀ t) 1 1 := by
    change PeriodicXY (liftX (d t).a) 1 1
    simpa only [hx t, hy t] using periodic_liftX _ _ _ (d t).per_a
  have vq (t : Time T) : PeriodicXY (v₀ t) 1 1 := by
    simpa only [hx t, hy t] using (d t).per_V
  have pq (t : Time T) : PeriodicXY (p₀ t) 1 1 := by
    simpa only [hx t, hy t] using (d t).per_p
  have ρq (t : Time T) : PeriodicXY (ρ₀ t) 1 1 := by
    simpa only [hx t, hy t] using (d t).per_rho
  have ηq (t : Time T) : PeriodicXY (η₀ t) 1 1 := by
    change PeriodicXY (liftY (d t).eta) 1 1
    simpa only [hx t, hy t] using periodic_liftY _ _ _ (d t).per_eta
  have bq (t : Time T) : PeriodicXY (b₀ t) 1 1 := by
    change PeriodicXY (liftY (d t).b) 1 1
    simpa only [hx t, hy t] using periodic_liftY _ _ _ (d t).per_b
  have qq (t : Time T) : PeriodicXY (q₀ t) 1 1 := by
    change PeriodicXY (liftX (d t).q) 1 1
    simpa only [hx t, hy t] using periodic_liftX _ _ _ (d t).per_q
  have rq (t : Time T) : PeriodicXY (r₀ t) 1 1 := by
    change PeriodicXY (liftX (d t).r) 1 1
    simpa only [hx t, hy t] using periodic_liftX _ _ _ (d t).per_r
  have sq (t : Time T) : PeriodicXY (s₀ t) 1 1 := by
    simpa only [hx t, hy t] using (d t).per_aw.map Real.sqrt
  have hq : HigherSpatialJetContinuity (s+2) q₀ := by
    have e : q₀ = fun t => liftX (marginal 1 (d t).p) := by
      funext t z
      change marginal (d t).Ly (d t).p z.1 = _
      rw [hy t]
      rfl
    rw [e]
    exact hd.density.marginal 1
  have hr : HigherSpatialJetContinuity (s+2) r₀ := by
    have e : r₀ = fun t => liftX (marginal 1 (fun z => (d t).V z * (d t).p z)) := by
      funext t z
      change marginal (d t).Ly (fun w => (d t).V w * (d t).p w) z.1 = _
      rw [hy t]
      rfl
    rw [e]
    exact (hd.variance.mul hd.density).marginal 1
  have hM := hr.div hq (fun t z => ((d t).q_pos z.1).ne')
  have hw := hd.variance.div hM (fun t z => ((d t).M_pos z.1).ne')
  have hs : HigherSpatialJetContinuity (s+2) s₀ :=
    (hd.localVariance.mul hw).sqrt (fun t z => (d t).aw_pos z)
  let a : Z (hT := hT) (s := s) := periodicTimeAlgebraOfSmoothFamily a₀ hd.localVariance aq
  let v : Z (hT := hT) (s := s) := periodicTimeAlgebraOfSmoothFamily v₀ hd.variance vq
  let p : Z (hT := hT) (s := s) := periodicTimeAlgebraOfSmoothFamily p₀ hd.density pq
  let ρ : Z (hT := hT) (s := s) := periodicTimeAlgebraOfSmoothFamily ρ₀ hd.correlation ρq
  let η : Z (hT := hT) (s := s) := periodicTimeAlgebraOfSmoothFamily η₀ hd.volatility ηq
  let b : Z (hT := hT) (s := s) := periodicTimeAlgebraOfSmoothFamily b₀ hd.drift bq
  let sqrtc : Z (hT := hT) (s := s) := periodicTimeAlgebraOfSmoothFamily s₀ hs sq
  have ea := eval_periodicTimeAlgebraOfSmoothFamily (hT := hT) a₀ hd.localVariance aq
  have ev := eval_periodicTimeAlgebraOfSmoothFamily (hT := hT) v₀ hd.variance vq
  have ep := eval_periodicTimeAlgebraOfSmoothFamily (hT := hT) p₀ hd.density pq
  have eρ := eval_periodicTimeAlgebraOfSmoothFamily (hT := hT) ρ₀ hd.correlation ρq
  have eη := eval_periodicTimeAlgebraOfSmoothFamily (hT := hT) η₀ hd.volatility ηq
  have eb := eval_periodicTimeAlgebraOfSmoothFamily (hT := hT) b₀ hd.drift bq
  have es := eval_periodicTimeAlgebraOfSmoothFamily (hT := hT) s₀ hs sq
  have eq (tx : Time T × PeriodicUnitCell) :
      PeriodicSobolevTimeAlgebra.evalAlgHom tx (periodicPriceFibreAverage p) = q₀ tx.1 tx.2.val :=
    (eval_periodic_fibre_marginals v p (d tx.1) (hy tx.1) tx.1 (fun z => ep (tx.1,z))
      (fun z => ev (tx.1,z)) tx.2).1
  have er (tx : Time T × PeriodicUnitCell) :
      PeriodicSobolevTimeAlgebra.evalAlgHom tx (periodicPriceFibreAverage (v*p)) = r₀ tx.1 tx.2.val :=
    (eval_periodic_fibre_marginals v p (d tx.1) (hy tx.1) tx.1 (fun z => ep (tx.1,z))
      (fun z => ev (tx.1,z)) tx.2).2
  have ua : IsUnit a :=
    isUnit_of_eval_eq_nonzero_smoothFamily a a₀ hd.localVariance aq (fun t z => ((d t).pa z.1).ne') ea
  have uv : IsUnit v :=
    isUnit_of_eval_eq_nonzero_smoothFamily v v₀ hd.variance vq (fun t z => ((d t).pV z).ne') ev
  have uq : IsUnit (periodicPriceFibreAverage p) :=
    isUnit_of_eval_eq_nonzero_smoothFamily _ q₀ hq qq (fun t z => ((d t).q_pos z.1).ne') eq
  have ur : IsUnit (periodicPriceFibreAverage (v*p)) :=
    isUnit_of_eval_eq_nonzero_smoothFamily _ r₀ hr rq (fun t z => ((d t).r_pos z.1).ne') er
  have eall (i : Fin 6) (tx : Time T × PeriodicUnitCell) :=
    eval_periodicSourceTangentCoefficients_physical a v p ρ η b sqrtc (d tx.1) (hx tx.1) (hy tx.1) tx.1
      uq ur (fun z => ea (tx.1,z)) (fun z => ep (tx.1,z)) (fun z => ev (tx.1,z))
      (fun z => eρ (tx.1,z)) (fun z => eη (tx.1,z)) (fun z => eb (tx.1,z)) (fun z => es (tx.1,z)) i tx.2
  refine ⟨a,v,p,ρ,η,b,sqrtc,?_,ua,uv,uq,ur,?_,?_,eall⟩
  · intro tx
    exact ⟨ea tx, ev tx, ep tx, eρ tx, eη tx, eb tx⟩
  · apply PeriodicSobolevTimeAlgebra.ext_eval
    intro tx
    have h₀ : PeriodicSobolevTimeAlgebra.evalAlgHom tx (periodicPhysicalPriceCoefficient a v p)
        = (d tx.1).aw tx.2.val := eall 0 tx
    rw [map_pow, show PeriodicSobolevTimeAlgebra.evalAlgHom tx sqrtc = _ from es tx, h₀]
    exact Real.sq_sqrt ((d tx.1).aw_pos tx.2.val).le
  · intro tx
    rw [show PeriodicSobolevTimeAlgebra.evalAlgHom tx sqrtc = _ from es tx]
    exact Real.sqrt_pos.2 ((d tx.1).aw_pos tx.2.val)

/-- The state slice of the periodic parabolic residual with its data fixed. -/
noncomputable def periodicParabolicStateResidual
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s)) (u : periodicRenormalizedHigherEnergyGraph hT s) :
    Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T)) :=
  periodicRenormalizedRate hT s u -
    periodicPhysicalNonlinearSource a v p ρ η b sqrtc 0 0 (periodicRenormalizedState hT s u) 0 0 0


set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 110000 in
private theorem canonical_residual_diff_eq
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    (d : P × Time T → TorusLSVData) (hx : ∀ q, (d q).Lx = 1) (hy : ∀ q, (d q).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d) (q : P)
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s))
    (uq : IsUnit (periodicPriceFibreAverage p)) (ur : IsUnit (periodicPriceFibreAverage (v*p)))
    (he : ∀ i (tx : Time T × PeriodicUnitCell),
      let w := (![periodicPhysicalPriceCoefficient a v p, p,
        v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ,
        ρ * η * sqrtc, η^2, b] : Fin 6 → Z (hT := hT) (s := s)) i
      let qt := (q, tx.1)
      PeriodicSobolevTimeAlgebra.evalAlgHom tx w =
        (tangentHigherSmoothCoefficients (d qt) (hx qt) (hy qt) i).val tx.2.val) :
    fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0 =
      (tangentHigherPhysicalParabolicOperator hT s d hx hy hd q).comp (periodicRenormalizedToOriginal hT s) := by
  let w : Fin 6 → Z (hT := hT) (s := s) := ![periodicPhysicalPriceCoefficient a v p, p,
    v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ,
    ρ * η * sqrtc, η^2, b]
  have hg := periodicTangentCoefficients_ae_of_eval (hT := hT) (s := s) d hx hy hd q w he
  exact fderiv_periodicParabolicResidual_state_eq_physical (hT := hT) (s := s)
    d hx hy hd q a v p ρ η b sqrtc uq ur hg

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The canonical reference realizes the physical tangent and the smooth
spatial coefficients of the source at the same time. -/
theorem exists_periodicParabolicResidual_state_eq_physical_with_coefficients
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    (d : P × Time T → TorusLSVData)
    (hx : ∀ q, (d q).Lx = 1) (hy : ∀ q, (d q).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d) (q : P) :
    ∃ a v p ρ η b sqrtc : Z (hT := hT) (s := s),
      (∀ tx : Time T × PeriodicUnitCell,
        let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
        let g := d (q,tx.1)
        let z := tx.2.val
        ev a = g.a z.1 ∧ ev v = g.V z ∧ ev p = g.p z ∧ ev ρ = g.rho z ∧
          ev η = g.eta z.2 ∧ ev b = g.b z.2) ∧
      IsUnit a ∧ IsUnit v ∧ IsUnit (periodicPriceFibreAverage p) ∧
        IsUnit (periodicPriceFibreAverage (v*p)) ∧
        sqrtc^2 = periodicPhysicalPriceCoefficient a v p ∧
        (∀ tx : Time T × PeriodicUnitCell, 0 < PeriodicSobolevTimeAlgebra.evalAlgHom tx sqrtc) ∧
        (∀ i (tx : Time T × PeriodicUnitCell),
          let w := (![periodicPhysicalPriceCoefficient a v p, p,
            v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ,
            ρ * η * sqrtc, η^2, b] : Fin 6 → Z (hT := hT) (s := s)) i
          PeriodicSobolevTimeAlgebra.evalAlgHom tx w =
            (tangentHigherSmoothCoefficients (d (q,tx.1)) (hx (q,tx.1)) (hy (q,tx.1)) i).val tx.2.val) ∧
        fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0 =
          (tangentHigherPhysicalParabolicOperator hT s d hx hy hd q).comp (periodicRenormalizedToOriginal hT s) := by
  let j (t : Time T) := (q,t)
  have cj : Continuous j := continuous_const.prodMk continuous_id
  have hc : TangentHigherPrimitiveContinuity (s+2) (fun t => d (j t)) :=
    ⟨hd.density.pullback j cj, hd.variance.pullback j cj, hd.correlation.pullback j cj,
      hd.localVariance.pullback j cj, hd.volatility.pullback j cj, hd.drift.pullback j cj⟩
  obtain ⟨a,v,p,ρ,η,b,sqrtc,hfields,ua,uv,uq,ur,hs,hpos,he⟩ :=
    exists_periodicPhysicalReferenceTimeAlgebra (hT := hT) (s := s)
      (fun t => d (j t)) (fun t => hx (j t)) (fun t => hy (j t)) hc
  have hJ := canonical_residual_diff_eq (hT := hT) (s := s) d hx hy hd q a v p ρ η b sqrtc uq ur he
  exact ⟨a,v,p,ρ,η,b,sqrtc,hfields,ua,uv,uq,ur,hs,hpos,he,hJ⟩


set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 135000 in
/-- The canonical periodic reference data realize the physical residual
derivative on the renormalized graph. -/
theorem exists_periodicParabolicResidual_state_eq_physical
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    (d : P × Time T → TorusLSVData)
    (hx : ∀ q, (d q).Lx = 1) (hy : ∀ q, (d q).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+2) d) (q : P) :
    ∃ a v p ρ η b sqrtc : Z (hT := hT) (s := s),
      (∀ tx : Time T × PeriodicUnitCell,
        let ev := PeriodicSobolevTimeAlgebra.evalAlgHom tx
        let g := d (q,tx.1)
        let z := tx.2.val
        ev a = g.a z.1 ∧ ev v = g.V z ∧ ev p = g.p z ∧ ev ρ = g.rho z ∧
          ev η = g.eta z.2 ∧ ev b = g.b z.2) ∧
      IsUnit a ∧ IsUnit v ∧ IsUnit (periodicPriceFibreAverage p) ∧
        IsUnit (periodicPriceFibreAverage (v*p)) ∧
        sqrtc^2 = periodicPhysicalPriceCoefficient a v p ∧
        (∀ tx : Time T × PeriodicUnitCell, 0 < PeriodicSobolevTimeAlgebra.evalAlgHom tx sqrtc) ∧
        fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0 =
          (tangentHigherPhysicalParabolicOperator hT s d hx hy hd q).comp (periodicRenormalizedToOriginal hT s) := by
  obtain ⟨a,v,p,ρ,η,b,sqrtc,hfields,ua,uv,uq,ur,hs,hpos,_,hJ⟩ :=
    exists_periodicParabolicResidual_state_eq_physical_with_coefficients (hT := hT) (s := s) d hx hy hd q
  exact ⟨a,v,p,ρ,η,b,sqrtc,hfields,ua,uv,uq,ur,hs,hpos,hJ⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- An appendix estimate on the physical operator bounds the inverse
of the state residual derivative in the actual Section 5 norm. -/
theorem periodicParabolicStateResidual_inverse_bound
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s))
    (L : periodicHigherEnergyGraph 1 1 T s →L[ℝ]
      Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T)))
    (hL : L.IsInvertible)
    (hJ : fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0 =
      L.comp (periodicRenormalizedToOriginal hT s))
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ f, periodicHigherRenormalizedGraphNorm hT s (L.inverse f) ≤ B * ‖f‖) :
    let J := fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0
    J.IsInvertible ∧ ‖J.inverse‖ ≤ B := by
  dsimp only
  rw [hJ]
  exact periodicRenormalizedInverse_bound hT s L hL hB hb

end DufetelleMath.MathematicalFinance
