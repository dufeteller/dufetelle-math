/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyScalarProjection

/-! The exact scalar entropy balance to subtract from the joint
entropy identity in Lemma 15.14. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV

/-- At each time in the interval, integration by parts on the price
circle gives the scalar entropy production and the coefficient term. -/
theorem ClassicalPeriodicScalarDensity.entropy_rate {S : SmoothPeriodicScalarInput}
    (Q : ClassicalPeriodicScalarDensity S) (t : ℝ) (ht : t ∈ Icc 0 S.T) :
    let q := fun x => Q.jet 0 (t,x)
    let qx := fun x => Q.jet 1 (t,x)
    let ax := fun x => partialY S.a (t,x)
    let axx := fun x => partialY (partialY S.a) (t,x)
    (∫ x in Icc 0 S.L, (1+Real.log (q x))*
      ((scalarProductJet S.a Q.jet 2 (t,x)+scalarProductJet S.a Q.jet 1 (t,x))/2)) =
      (∫ x in Icc 0 S.L, ((axx x+ax x)*q x-S.a (t,x)*qx x^2/q x)/2) := by
  intro q qx ax axx
  let G := fun x => scalarProductJet S.a Q.jet 1 (t,x)+scalarProductJet S.a Q.jet 0 (t,x)
  let Gx := fun x => scalarProductJet S.a Q.jet 2 (t,x)+scalarProductJet S.a Q.jet 1 (t,x)
  let H := fun x => 1+Real.log (q x)
  let Hx := fun x => qx x/q x
  let a := fun x => S.a (t,x)
  let B := fun x => ax x+a x
  let Bx := fun x => axx x+ax x
  let C := fun x => a x*qx x^2/q x
  have cq : Continuous q := (Q.continuous 0).comp (continuous_const.prodMk continuous_id)
  have cq' : Continuous qx := (Q.continuous 1).comp (continuous_const.prodMk continuous_id)
  have qpos (x : ℝ) := Q.positive t ht x
  have dH (x : ℝ) : HasDerivAt H (Hx x) x :=
    ((Q.spatial 0 t x).log (qpos x).ne').const_add 1
  have hHx : Continuous Hx := cq'.div cq (fun x => (qpos x).ne')
  have dG (x : ℝ) : HasDerivAt G (Gx x) x :=
    (scalarProductJet_hasDerivAt S.a S.smooth_a Q.jet Q.spatial 1 t x).add
      (scalarProductJet_hasDerivAt S.a S.smooth_a Q.jet Q.spatial 0 t x)
  have cGx : Continuous Gx :=
    ((scalarProductJet_continuous S.a S.smooth_a Q.jet Q.continuous 2).add
      (scalarProductJet_continuous S.a S.smooth_a Q.jet Q.continuous 1)).comp
      (continuous_const.prodMk continuous_id)
  have pH : Function.Periodic H S.L := (Q.periodic 0 t).comp (fun u => 1+Real.log u)
  have pG : Function.Periodic G S.L :=
    (scalarProductJet_periodic S.L S.a S.smooth_a S.periodic_a Q.jet Q.periodic 1 t).add
      (scalarProductJet_periodic S.L S.a S.smooth_a S.periodic_a Q.jet Q.periodic 0 t)
  have h₁ := periodic_ibp_Icc H Hx G Gx S.L S.hL.le pH pG dH dG hHx cGx
  have cA : Continuous a := S.smooth_a.continuous.comp (continuous_const.prodMk continuous_id)
  have cAx : Continuous ax := (smooth_partialY _ S.smooth_a).continuous.comp
    (continuous_const.prodMk continuous_id)
  have cAxx : Continuous axx := (smooth_partialY _ (smooth_partialY _ S.smooth_a)).continuous.comp
    (continuous_const.prodMk continuous_id)
  have dB (x : ℝ) : HasDerivAt B (Bx x) x :=
    (smooth_slice_derivative_y _ (smooth_partialY _ S.smooth_a) t x).add
      (smooth_slice_derivative_y _ S.smooth_a t x)
  have pB : Function.Periodic B S.L :=
    (partialY_spatial_periodic S.a S.smooth_a S.L S.periodic_a t).add (S.periodic_a t)
  have h₂ := periodic_ibp_Icc B Bx q qx S.L S.hL.le pB (Q.periodic 0 t) dB (Q.spatial 0 t)
    (cAxx.add cAx) cq'
  have e (x : ℝ) : Hx x*G x=C x+B x*qx x := by
    change qx x/q x*(ax x*q x+a x*qx x+a x*q x)=_
    dsimp only [C,B]
    have hn : q x≠0 := (qpos x).ne'
    field_simp [hn]
    ring
  have iC : IntegrableOn C (Icc 0 S.L) :=
    ((cA.mul (cq'.pow 2)).div cq (fun x => (qpos x).ne')).integrableOn_Icc
  have iB : IntegrableOn (fun x => B x*qx x) (Icc 0 S.L) :=
    ((cAx.add cA).mul cq').integrableOn_Icc
  have iBx : IntegrableOn (fun x => Bx x*q x) (Icc 0 S.L) :=
    ((cAxx.add cAx).mul cq).integrableOn_Icc
  change (∫ x in Icc 0 S.L, H x*(Gx x/2))=∫ x in Icc 0 S.L, (Bx x*q x-C x)/2
  simp_rw [← mul_div_assoc]
  rw [integral_div,integral_div,integral_sub iBx iC,h₁]
  simp_rw [e]
  rw [integral_add iC iB,h₂]
  ring

/-- The classical scalar entropy identity includes the original
initial marginal and holds up to the two endpoints. -/
theorem ClassicalPeriodicScalarDensity.entropy_balance {S : SmoothPeriodicScalarInput}
    (Q : ClassicalPeriodicScalarDensity S) (t : ℝ) (ht : t ∈ Icc 0 S.T) :
    let E := fun r => ∫ x in Icc 0 S.L, Q.jet 0 (r,x)*Real.log (Q.jet 0 (r,x))
    E t-E 0 = ∫ r in 0..t, ∫ x in Icc 0 S.L,
      ((partialY (partialY S.a) (r,x)+partialY S.a (r,x))*Q.jet 0 (r,x)-
        S.a (r,x)*Q.jet 1 (r,x)^2/Q.jet 0 (r,x))/2 := by
  intro E
  let R := Icc (0:ℝ) S.T ×ˢ Icc 0 S.L
  let z := Q.jet 0
  let V := fun w => (scalarProductJet S.a Q.jet 2 w+scalarProductJet S.a Q.jet 1 w)/2
  let F := fun w => z w*Real.log (z w)
  let D := fun w => (1+Real.log (z w))*V w
  have cz : ContinuousOn z R := (Q.continuous 0).continuousOn
  have cLog : ContinuousOn (fun w => Real.log (z w)) R :=
    cz.log (fun w hw => (Q.positive _ hw.1 _).ne')
  have cF : ContinuousOn F R := cz.mul cLog
  have cV : ContinuousOn V R :=
    (((scalarProductJet_continuous S.a S.smooth_a Q.jet Q.continuous 2).add
      (scalarProductJet_continuous S.a S.smooth_a Q.jet Q.continuous 1)).div_const 2).continuousOn
  have cD : ContinuousOn D R := (continuousOn_const.add cLog).mul cV
  let L := fun r => ∫ x in Icc 0 S.L, D (r,x)
  have cE : ContinuousOn E (Icc 0 S.T) :=
    continuousOn_integral_price_interval S.T S.L S.hT.le S.hL.le _ cF
  have cL : ContinuousOn L (Icc 0 S.T) :=
    continuousOn_integral_price_interval S.T S.L S.hT.le S.hL.le _ cD
  have dE (r : ℝ) (hr : r∈Ioo 0 S.T) : HasDerivAt E (L r) r := by
    obtain ⟨l,hl₀,hlr⟩ := exists_between hr.1
    obtain ⟨u,hru,huT⟩ := exists_between hr.2
    have hsub : Icc l u ×ˢ Icc 0 S.L ⊆ R :=
      fun w hw => ⟨⟨hl₀.le.trans hw.1.1,hw.1.2.trans huT.le⟩,hw.2⟩
    refine hasDerivAt_integral_compact_local volume isCompact_Icc measurableSet_Icc _ _
      hlr hru (cF.mono hsub) (cD.mono hsub) (fun s hs x hx => ?_)
    have hs' : s∈Ioo 0 S.T := ⟨hl₀.trans_le hs.1,hs.2.trans_lt huT⟩
    have dq := (Q.time_equation 0 s (Ioo_subset_Icc_self hs') x).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
    have hq := (Q.positive s (Ioo_subset_Icc_self hs') x).ne'
    convert dq.mul (dq.log hq) using 1
    change D (s,x) = _
    dsimp [D,V,z]
    field_simp [hq]
    ring
  have ss : Icc 0 t ⊆ Icc 0 S.T := Icc_subset_Icc_right ht.2
  have iL : IntervalIntegrable L volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 ((cL.mono ss).integrableOn_compact isCompact_Icc)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (cE.mono ss)
    (fun r hr => dE r ⟨hr.1,hr.2.trans_le ht.2⟩) iL
  rw [← he]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  exact (ae_restrict_mem measurableSet_Ioc).mono (fun r hr =>
    Q.entropy_rate r (ss (Ioc_subset_Icc_self hr)))

end LSV
