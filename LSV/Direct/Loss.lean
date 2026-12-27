/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Sections
import LSV.Interval.FibreDissipation
import LSV.Interval.GradientCost
import LSV.Interval.ScorePowers

/-!
# Dissipation and integrability of the two scores

The tests in this calculation are defined on the entire plane.
-/

/-! ## Score losses on a fibre -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D}

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d) (v : ι → ℝ)

def plane_centeredGradient (x : ℝ) := A.plane_priceGradient φ v x (A.plane_tiltedDx φ v x)

def plane_factorLoss (D : Directions d) (x y : ℝ) :=
  -(1/2:ℝ) * (A.plane_factorGradient φ v x y)^2 +
    A.plane_factorGradient φ v x y * D.drift (A.t,x,y)

def plane_crossLoss (D : Directions d) (x y : ℝ) :=
  A.plane_centeredGradient φ v x y *
    (D.mixed (A.t,x,y) + d.rho (A.t,x,y) * A.plane_factorGradient φ v x y)

def plane_entropyLoss (D : Directions d) (H : Target d) (x S y : ℝ) :=
  A.plane_priceLoss φ v D H x S y + A.plane_factorLoss φ v D x y - A.plane_crossLoss φ v D x y

def plane_dissipation (x y : ℝ) :=
  (A.plane_centeredGradient φ v x y)^2 + (A.plane_factorGradient φ v x y)^2

theorem plane_gradient_slow (B : Bounds P D) (H : Target d) (x : ℝ) :
    P.Slow A.t (A.plane_centeredGradient φ v x) ∧ P.Slow A.t (A.plane_factorGradient φ v x) ∧
    P.Slow A.t (A.plane_dissipation φ v x) := by
  have hp : P.Slow A.t (A.plane_centeredGradient φ v x) :=
    ((A.fibre v x).slow_sqrt B H x).mul (A.plane_priceScore_slow φ v x)
  have hg := (B.basic_growth A.ht x).2.2.1.mul (A.plane_factorScore_slow φ v x)
  exact ⟨hp,hg,hp.sq.add hg.sq⟩

theorem plane_loss_slow {x : ℝ} (h : B.Good A.t x) (H : Target d) (S : ℝ) :
    P.Slow A.t (A.plane_priceLoss φ v D H x S) ∧ P.Slow A.t (A.plane_factorLoss φ v D x) ∧
    P.Slow A.t (A.plane_crossLoss φ v D x) := by
  obtain ⟨hp,hg,_⟩ := A.plane_gradient_slow φ v B H x
  obtain ⟨hd,hk,_⟩ := h.growth A.ht
  have hn : P.Slow A.t (fun y => -((A.fibre v x).variance x y / 2)) := by
    rw [show (fun y => -((A.fibre v x).variance x y / 2)) =
      (fun y => -(1/2:ℝ) * (A.fibre v x).variance x y) by funext y; ring]
    exact ((A.fibre v x).slow_variance B x).const_mul A.ht _
  exact ⟨(hn.mul (A.plane_cost_slow φ v h)).add ((A.plane_priceScore_slow φ v x).const_mul A.ht _),
    (hg.sq.const_mul A.ht _).add (hg.mul hd),
    hp.mul (hk.add ((B.basic_growth A.ht x).2.2.2.2.mul hg))⟩

theorem plane_loss_integral {x : ℝ} (h : B.Good A.t x) (H : Target d) (S : ℝ) :
    Integrable (A.plane_entropyLoss φ v D H x S) (A.fibre v x).law ∧
    (∫ y, A.plane_entropyLoss φ v D H x S y ∂(A.fibre v x).law) =
      (∫ y, A.plane_priceLoss φ v D H x S y ∂(A.fibre v x).law) +
      (∫ y, A.plane_factorLoss φ v D x y ∂(A.fibre v x).law) -
      ∫ y, A.plane_crossLoss φ v D x y ∂(A.fibre v x).law := by
  let m := A.fibre v x
  obtain ⟨hp,hg,hc⟩ := A.plane_loss_slow φ v h H S
  refine ⟨m.integrable_slow ((hp.add hg).sub hc),?_⟩
  unfold plane_entropyLoss
  rw [integral_sub (m.integrable_slow (hp.add hg)) (m.integrable_slow hc),
    integral_add (m.integrable_slow hp) (m.integrable_slow hg)]

end Family
end
end LSV.Interval

/-! ## Local quadratic estimate -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

private theorem local_form {a w ρ R J u v k l b C s U M : ℝ} (hc : |ρ| ≤ R) (hr : R < 1)
    (ha : 0 < a) (hw : 0 < w) (hm : a ≤ M)
    (hj : (J / (2 * sqrt (a*w)))^2 ≤ C*s) (hb : b^2 + k^2 + l^2 ≤ U) :
    -(a*w/2)*((u+l)*u) + J/2*u + (-(1/2:ℝ)*v^2 + v*b) -
      sqrt (a*w)*u*(k + ρ*v) + (1-R)/4*((sqrt (a*w)*u)^2+v^2) ≤
      3/(1-R)*(C*s + U + M*(w*l^2)) := by
  let r := sqrt (a*w)
  have hp : 0 < r := sqrt_pos.mpr (mul_pos ha hw)
  have he : r^2 = a*w := sq_sqrt (mul_pos ha hw).le
  have h := dissipative_form hc hr (r*u) v (J/(2*r)) k (r/2*l) b
  have hh : (r/2*l)^2 ≤ M*(w*l^2) := by
    rw [mul_pow,div_pow,he]
    linarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hw.le (sq_nonneg l)),
      mul_nonneg (mul_pos ha hw).le (sq_nonneg l)]
  refine le_trans (le_trans (le_of_eq ?_) h) ?_
  · change -(a*w/2)*((u+l)*u) + J/2*u + (-(1/2:ℝ)*v^2 + v*b) -
      r*u*(k + ρ*v) + (1-R)/4*((r*u)^2+v^2) = _
    rw [← he]
    field_simp
    ring
  · rw [div_mul_eq_mul_div 3]
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hr).le
    change (J/(2*r))^2 ≤ C*s at hj
    linarith [sq_nonneg b,sq_nonneg l]

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D}

theorem Target.plane_local_dissipation (H : Target d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → PlaneTest d)
      (v : ι → ℝ) (x S : ℝ), B.Good A.t x → |H.ax (A.t,x)| ≤ H.K →
      ∀ᵐ y ∂(A.fibre v x).law,
        A.t^2 * (A.plane_entropyLoss φ v D H x S y + d.margin * A.plane_dissipation φ v x y) ≤
        3/(1-d.rhoStar)*(C*d.source A.t x S (A.fibre v x).law y +
          A.t^2 * ((2*B.C)*P.R (A.t,y) +
            H.amax * (d.weight A.t x (A.fibre v x).law y * D.l (A.t,x,y)^2))) := by
  obtain ⟨C,hC,h⟩ := H.price_error
  refine ⟨C,hC,fun ι _ A φ v x S hg hx => ?_⟩
  let m := A.fibre v x
  have ha := H.amin_pos.trans_le (H.bounds _ A.ht x).1
  filter_upwards [m.supported,m.ac.ae_le hg.2.2] with y hy hy'
  have hw : 0 < d.weight A.t x m.law y :=
    div_pos (d.V_pos _ A.ht x _ hy) (m.calibrated B x).2.1
  have hf := local_form (u := A.plane_priceScore φ v x y) (v := A.plane_factorGradient φ v x y)
    (d.correlation _ A.ht x _ hy) d.rho_lt ha hw (H.bounds _ A.ht x).2
    (h _ A.ht x S _ hx hw) hy'
  refine (mul_le_mul_of_nonneg_left hf (sq_nonneg A.t)).trans_eq ?_
  dsimp only [Model.source,m]
  ring

end
end LSV.Interval

/-! ## A conditional entropy bound -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}

theorem Bounds.plane_fibre_dissipation (B : Bounds P D) (H : Target d) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → PlaneTest d)
      (v : ι → ℝ) (x S : ℝ), B.Good A.t x → |H.ax (A.t,x)| ≤ H.K →
      B.OnSection A.t x (A.fibre v x).law →
      let m := (A.fibre v x).law
      A.t^2 * ((∫ y, A.plane_entropyLoss φ v D H x S y ∂m) +
        d.margin * ∫ y, A.plane_dissipation φ v x y ∂m) ≤
        C * (∫ y, d.source A.t x S m y ∂m) + K * (∫ y, P.R (A.t,y) ∂m) := by
  obtain ⟨C,hC,h⟩ := H.plane_local_dissipation (B := B)
  obtain ⟨_,_,hs⟩ := B.fibre_source (Real.HolderConjugate.conjExponent B.one_lt)
  have hc := B.positive
  have ha := H.amin_pos.trans_le H.ordered
  have hr := sub_pos.mpr d.rho_lt
  have ht := d.T_pos
  let k := 3/(1-d.rhoStar)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k*C,k*d.T^2*(2*B.C)*(1+H.amax),by positivity,by positivity,?_⟩
  intro ι _ A φ v x S hg hx hl m
  let f := A.fibre v x
  have hR : Integrable (fun y => P.R (A.t,y)) m := f.integrable_R
  have hR' : 0 ≤ ∫ y, P.R (A.t,y) ∂m :=
    integral_nonneg_of_ae (f.supported.mono fun _ hy => (P.R_pos A.ht hy).le)
  have hi := (hs A.t A.ht x S m inferInstance f.supported hR).1
  obtain ⟨hj,hj'⟩ := B.tilted_derivative A.ht x f.supported hR hl
  have h₁ := (A.plane_loss_integral φ v hg H S).1
  have h₂ := f.integrable_slow (A.plane_gradient_slow φ v B H x).2.2
  have h₃ := (hR.const_mul (2*B.C)).fun_add (hj.const_mul H.amax)
  have h₄ := (hi.const_mul C).fun_add (h₃.const_mul (A.t^2))
  have he := integral_mono_ae
    ((h₁.fun_add (h₂.const_mul d.margin)).const_mul (A.t^2)) (h₄.const_mul k)
    (h ι A φ v x S hg hx)
  rw [integral_const_mul,integral_add h₁ (h₂.const_mul _),integral_const_mul,
    integral_const_mul,integral_add (hi.const_mul _) (h₃.const_mul _),
    integral_const_mul,integral_const_mul,integral_add (hR.const_mul _) (hj.const_mul _),
    integral_const_mul,integral_const_mul] at he
  refine he.trans ?_
  have h₅ := mul_le_mul_of_nonneg_left hj' (show 0 ≤ k*A.t^2*H.amax by positivity)
  have h₆ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ A.ht.1 A.ht.2 2)
    (show 0 ≤ k*(2*B.C)*(1+H.amax)*(∫ y, P.R (A.t,y) ∂m) by positivity)
  linarith only [h₅,h₆]

theorem Bounds.plane_entropy_dissipation (B : Bounds P D) (H : Target d) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → PlaneTest d),
      A.test = (fun i => (φ i).bounded) → ∀ (v : ι → ℝ) (x S : ℝ),
      B.Good A.t x → |H.ax (A.t,x)| ≤ H.K → B.OnSection A.t x (A.fibre v x).law →
      let m := (A.fibre v x).law
      2*A.t*(A.fibre v x).entropy + A.t^2 * (∫ y, A.plane_entropyLoss φ v D H x S y ∂m) +
        d.margin/2 * A.t^2 * (∫ y, A.plane_dissipation φ v x y ∂m) ≤
        C * (∫ y, d.source A.t x S m y ∂m) + K * (∫ y, P.R (A.t,y) ∂m) := by
  obtain ⟨C,K,hC,hK,h⟩ := B.plane_fibre_dissipation H
  obtain ⟨M,hM,he⟩ := B.plane_entropy_cost (half_pos d.margin_pos)
  refine ⟨C,K+M,hC,add_pos hK hM,?_⟩
  intro ι _ A φ hφ v x S hg hx hl m
  let f := A.fibre v x
  obtain ⟨_,hy,hd⟩ := A.plane_gradient_slow φ v B H x
  have hi := integral_mono (f.integrable_slow hy.sq) (f.integrable_slow hd)
    (fun y => le_add_of_nonneg_left (sq_nonneg (A.plane_centeredGradient φ v x y)))
  have hp := mul_le_mul_of_nonneg_left hi (mul_nonneg (half_pos d.margin_pos).le (sq_nonneg A.t))
  have h₁ := he ι A φ hφ v x
  have h₂ := h ι A φ v x S hg hx hl
  change 2*A.t*f.entropy ≤ d.margin/2*A.t^2 *
    (∫ y, (A.plane_factorGradient φ v x y)^2 ∂m) + M * (∫ y, P.R (A.t,y) ∂m) at h₁
  dsimp only [m,f] at *
  linarith only [hp,h₁,h₂]

end
end LSV.Interval

/-! ## Gradient costs on a time slab -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}

namespace Window
variable (W : Window P ι) (φ : ι → PlaneTest d) {θ : ℝ → ι → ℝ} (hc : Continuous θ)

def plane_gradientCost (θ : ℝ → ι → ℝ) (z : Cylinder) :=
  (W.family z.1.1).plane_dissipation φ (θ z.1.1) z.1.2 z.2

theorem plane_gradientCost_nonneg (θ : ℝ → ι → ℝ) (z : Cylinder) :
    0 ≤ W.plane_gradientCost φ θ z := add_nonneg (sq_nonneg _) (sq_nonneg _)

include hc in
theorem plane_test_measurable :
    Measurable (fun z : Cylinder =>
      plane_potentialTest φ (θ z.1.1) ((W.family z.1.1).scale) (z.1.2,z.2)) := by
  simp only [plane_potentialTest_apply]
  have hp (i : ι) := (φ i).φ.property.1.continuous
  have ht := W.time_continuous
  change Measurable (fun z : Cylinder =>
    (∑ i, θ z.1.1 i * (φ i).φ (z.1.2,z.2)) / (W.time z.1.1)^2)
  fun_prop

include hc in
theorem plane_gradientCost_measurable : Measurable (W.plane_gradientCost φ θ) := by
  let g (z : Cylinder) := testDx
    (plane_potentialTest φ (θ z.1.1) (W.family z.1.1).scale) (z.1.2,z.2)
  have hg : Measurable g := by
    simp only [g,plane_testDx_potential]
    exact W.plane_test_measurable (fun i => (φ i).dx) hc
  have hw : Measurable (fun z : Cylinder =>
      d.weight (W.time z.1.1) z.1.2 (W.state θ z.1).law z.2) :=
    (d.mV.comp W.current_measurable).div ((W.mean_measurable hc).comp measurable_fst)
  have hm : Measurable (fun w : ℝ × ℝ => (W.family w.1).plane_tiltedDx φ (θ w.1) w.2) := by
    simp only [Family.plane_tiltedDx,Family.tiltedMean,Fibre.average]
    exact ((W.u_measurable hc).mul
      (hw.mul hg)).stronglyMeasurable.integral_prod_right'.measurable
  have ha : Measurable (fun z : Cylinder => d.a (W.time z.1.1,z.1.2)) := d.ma.comp ((W.time_continuous.measurable.comp
    (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
  have hd : Measurable (fun z : Cylinder => (W.family z.1.1).plane_centeredGradient φ
      (θ z.1.1) z.1.2 z.2) := (ha.mul hw).sqrt.mul (hg.sub (hm.comp measurable_fst))
  have hy : Measurable (fun z : Cylinder => testDy
      (plane_potentialTest φ (θ z.1.1) (W.family z.1.1).scale) (z.1.2,z.2)) := by
    simp only [plane_testDy_potential]
    exact W.plane_test_measurable (fun i => (φ i).dy) hc
  have ht : Measurable (fun z : Cylinder => W.time z.1.1) :=
    W.time_continuous.measurable.comp (measurable_fst.comp measurable_fst)
  have he : Measurable (fun z : Cylinder => (W.family z.1.1).plane_factorGradient φ
      (θ z.1.1) z.1.2 z.2) :=
    (d.meta'.comp W.current_measurable).mul
      (hy.sub ((measurable_const.div (ht.pow_const (2 : ℕ))).mul
        (P.my.comp (ht.prodMk measurable_snd))))
  exact (hd.pow_const (2 : ℕ)).add (he.pow_const (2 : ℕ))

end Window
end
end LSV.Interval

/-! ## Moments of the tilted density -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type*} [Fintype ι] {r : ℝ}

private theorem score_power {a b w η : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hw : 0 < w) (hη : 0 < η) (hr : 1 < r) (hr' : r < 2) (t H g : ℝ) :
    |t*H|^r + |t*g|^r ≤
      (b⁻¹ + 1)*t^2 * ((sqrt (a*w)*H)^2 + (η*g)^2) +
      ((w⁻¹)^(r/(2-r)) + η^(-2*(r/(2-r)))) := by
  have hx := remove_weight hr hr' hw (t*H)
  have hy := remove_weight hr hr' (sq_pos_of_pos hη) (t*g)
  rw [inv_rpow hw.le,← rpow_neg hw.le,neg_mul,Real.rpow_neg hη.le,
    Real.rpow_mul hη.le,Real.rpow_two,← rpow_neg (sq_nonneg _),
    mul_pow (sqrt _),sq_sqrt (mul_pos (hb.trans_le ha) hw).le]
  have h₁ : 1 ≤ b⁻¹*a := (one_le_inv_mul₀ hb).mpr ha
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ t^2*w*H^2 by positivity)
  have h₃ : 0 ≤ t^2*a*w*H^2 := by have := hb.trans_le ha; positivity
  have h₄ : 0 ≤ b⁻¹*t^2*(η*g)^2 := by positivity
  linarith only [hx,hy,h₂,h₃,h₄]

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d) (v : ι → ℝ)

def plane_tiltedPowers (r x y : ℝ) :=
  |A.t * A.plane_priceScore φ v x y|^r + |A.t * A.plane_factorScore φ v x y|^r

theorem plane_tiltedPowers_measurable (r x : ℝ) : Measurable (A.plane_tiltedPowers φ v r x) :=
  (((A.plane_priceScore_slow φ v x).measurable.const_mul A.t).norm.pow_const r).add
    (((A.plane_factorScore_slow φ v x).measurable.const_mul A.t).norm.pow_const r)

end Family

theorem Bounds.plane_tilted_powers (H : Target d) (hr : B.Allows r) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → PlaneTest d)
      (v : ι → ℝ) (x : ℝ), let m := (A.fibre v x).law
      Integrable (A.plane_tiltedPowers φ v r x) m ∧
      (∫ y, A.plane_tiltedPowers φ v r x y ∂m) ≤
        C*A.t^2*(∫ y, A.plane_dissipation φ v x y ∂m) + K*(∫ y, P.R (A.t,y) ∂m) := by
  obtain ⟨K,hK,h⟩ := B.normalized_moments _ hr.one_lt_ratio hr.2.2
  obtain ⟨M,hM,hη⟩ := B.powers _ hr.one_lt_ratio hr.2.2
  have hb := H.amin_pos
  let C := H.amin⁻¹+1
  refine ⟨C,K+2*M,by unfold C; positivity,by positivity,?_⟩
  intro ι _ A φ v x m
  let f := A.fibre v x
  have hR : Integrable (fun y => P.R (A.t,y)) m := f.integrable_R
  obtain ⟨_,_,hp,_,_,hi,_,hk⟩ := h A.t A.ht x m inferInstance f.supported hR
  have hj := f.integrable_slow (A.plane_gradient_slow φ v B H x).2.2
  let G (y : ℝ) := C*A.t^2*A.plane_dissipation φ v x y +
    (((d.weight A.t x m y)⁻¹)^(r/(2-r)) + 2*M*P.R (A.t,y))
  have hg : Integrable G m :=
    (hj.const_mul (C*A.t^2)).fun_add (hi.fun_add (hR.const_mul _))
  have he : ∀ᵐ y ∂m, A.plane_tiltedPowers φ v r x y ≤ G y := by
    filter_upwards [f.supported] with y hy
    have hw : 0 < d.weight A.t x m y := div_pos (d.V_pos _ A.ht x _ hy) hp
    have hv := d.V_pos _ A.ht x _ hy
    have hu := hη A.t A.ht x y hy y hy
    rw [div_self hv.ne',one_rpow] at hu
    exact (score_power hb (H.bounds _ A.ht x).1 hw (d.eta_pos _ A.ht x _ hy)
      hr.1 hr.2.1 A.t (A.plane_priceScore φ v x y) (A.plane_factorScore φ v x y)).trans
        (add_le_add_right (add_le_add_right (by linarith only [hu] :
          d.eta (A.t,x,y)^(-2*(r/(2-r))) ≤ 2*M*P.R (A.t,y)) _) _)
  have ht : Integrable (A.plane_tiltedPowers φ v r x) m := by
    refine hg.mono' (A.plane_tiltedPowers_measurable φ v r x).aestronglyMeasurable ?_
    filter_upwards [he] with y hy
    exact (Real.norm_of_nonneg (show 0 ≤ A.plane_tiltedPowers φ v r x y by
      unfold Family.plane_tiltedPowers; positivity)).trans_le hy
  refine ⟨ht,(integral_mono_ae ht hg he).trans ?_⟩
  unfold G
  rw [integral_add (hj.const_mul _) (hi.fun_add (hR.const_mul _)),
    integral_add hi (hR.const_mul _),integral_const_mul,integral_const_mul]
  linarith only [hk]

end
end LSV.Interval

/-! ## Power estimates for the scores -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type*} [Fintype ι] {r : ℝ}

private theorem power_add (hr : 1 < r) (s u : ℝ) :
    |s + u|^r ≤ 2^(r-1) * (|s|^r + |u|^r) := by
  refine (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le s u) (zero_le_one.trans hr.le)).trans ?_
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
    (⟨|s|,abs_nonneg _⟩ : NNReal) (⟨|u|,abs_nonneg _⟩ : NNReal) hr.le

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d) (v : ι → ℝ)

def plane_centeredDx (x y : ℝ) :=
  testDx (plane_potentialTest φ v A.scale) (x,y) - A.plane_firstMean φ v x

def plane_jointScore (x S y : ℝ) := S + A.plane_centeredDx φ v x y

def plane_scorePowers (r x S y : ℝ) :=
  |A.t * A.plane_jointScore φ v x S y|^r + |A.t * A.plane_factorScore φ v x y|^r

theorem plane_centered_slow (x : ℝ) : P.Slow A.t (A.plane_centeredDx φ v x) :=
  (Potential.Slow.test P A.ht _ x).sub (Potential.Slow.const P A.ht _)

theorem plane_score_measurable (r x S : ℝ) : Measurable (A.plane_scorePowers φ v r x S) :=
  (((measurable_const.add (A.plane_centered_slow φ v x).measurable).const_mul
    A.t).norm.pow_const r).add
      (((A.plane_factorScore_slow φ v x).measurable.const_mul A.t).norm.pow_const r)

theorem plane_recenter_powers (hr : 1 < r) (x S : ℝ)
    (hi : Integrable (A.plane_tiltedPowers φ v r x) (A.fibre v x).law) :
    let m := (A.fibre v x).law
    Integrable (A.plane_scorePowers φ v r x S) m ∧
    (∫ y, A.plane_scorePowers φ v r x S y ∂m) ≤
      2^(r-1)*|A.t*S|^r + (2^(r-1)*2^r+1)*(∫ y, A.plane_tiltedPowers φ v r x y ∂m) := by
  intro m
  let f (y : ℝ) := A.t * A.plane_centeredDx φ v x y
  let c := A.t * A.plane_shift φ v x
  let g := A.plane_tiltedPowers φ v r x
  have hf : Integrable f m :=
    (A.fibre v x).integrable_slow ((A.plane_centered_slow φ v x).const_mul A.ht _)
  have he : (∫ y, f y ∂m) = 0 := by
    unfold f plane_centeredDx
    rw [integral_const_mul,integral_sub (test_integrable _ _ _) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    exact mul_eq_zero_of_right _ (sub_self _)
  have hb (y : ℝ) : |f y-c|^r ≤ g y := by
    have hu : f y-c = A.t * A.plane_priceScore φ v x y := by
      unfold f c plane_centeredDx plane_shift plane_priceScore
      ring
    rw [hu]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hj : Integrable (fun y => |f y-c|^r) m := by
    refine hi.mono' ((hf.aemeasurable.sub aemeasurable_const).norm.pow_const r).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => (Real.norm_of_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _)).trans_le (hb y)
  obtain ⟨_,hk,hk'⟩ := recenter_score hr f c hf he hj
  have hu := hk'.trans (mul_le_mul_of_nonneg_left (integral_mono hj hi hb) (by positivity))
  let G (y : ℝ) := 2^(r-1) * (|A.t*S|^r + |f y|^r) + g y
  have hi' : Integrable (fun _ : ℝ => |A.t*S|^r) m := integrable_const _
  have hG : Integrable G m := (((hi'.fun_add hk).const_mul _).fun_add hi)
  have hl (y : ℝ) : A.plane_scorePowers φ v r x S y ≤ G y := by
    have hh : A.t * A.plane_jointScore φ v x S y = A.t*S + f y := mul_add _ _ _
    rw [plane_scorePowers,hh]
    exact add_le_add (power_add hr _ _) (le_add_of_nonneg_left
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hs : Integrable (A.plane_scorePowers φ v r x S) m := by
    refine hG.mono' (A.plane_score_measurable φ v r x S).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => (Real.norm_of_nonneg (show 0 ≤ A.plane_scorePowers φ v r x S y by
      unfold plane_scorePowers; positivity)).trans_le (hl y)
  refine ⟨hs,(integral_mono hs hG hl).trans ?_⟩
  unfold G g
  rw [integral_add ((hi'.fun_add hk).const_mul _) hi,integral_const_mul,integral_add hi' hk,
    integral_const,probReal_univ,one_smul]
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)^(r-1))]

end Family

theorem Bounds.plane_score_powers (H : Target d) (hr : B.Allows r) :
    ∃ C K M : ℝ, 0 < C ∧ 0 < K ∧ 0 < M ∧
    ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → PlaneTest d)
      (v : ι → ℝ) (x S : ℝ), let m := (A.fibre v x).law
      Integrable (A.plane_scorePowers φ v r x S) m ∧
      (∫ y, A.plane_scorePowers φ v r x S y ∂m) ≤
        C*(A.t^2*(∫ y, A.plane_dissipation φ v x y ∂m)) +
        K*(∫ y, P.R (A.t,y) ∂m) + M*|A.t*S|^r := by
  obtain ⟨C,K,hC,hK,h⟩ := Bounds.plane_tilted_powers H hr
  let a := (2:ℝ)^(r-1)
  let b := a*2^r+1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b*C,b*K,a,by positivity,by positivity,ha,?_⟩
  intro ι _ A φ v x S m
  obtain ⟨hi,he⟩ := h ι A φ v x
  obtain ⟨hj,hj'⟩ := A.plane_recenter_powers φ v hr.1 x S hi
  refine ⟨hj,hj'.trans ?_⟩
  have hu := mul_le_mul_of_nonneg_left he hb.le
  dsimp only [b,a,m] at *
  linarith only [hu]

end
end LSV.Interval
