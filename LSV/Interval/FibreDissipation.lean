/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LocalDissipation
import LSV.Interval.EntropyCost

/-!
# Rank-independent dissipation on each fibre

Integrate the local coercivity estimate, apply the two-draw bound
on the tilted slope and absorb the entropy contribution into half
of the factor dissipation. Both constants precede the choice of L.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}

theorem Bounds.fibre_dissipation (B : Bounds P D) (H : Target d) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → InteriorTest d)
      (v : ι → ℝ) (x S : ℝ), B.Good A.t x → |H.ax (A.t,x)| ≤ H.K →
      B.OnSection A.t x (A.fibre v x).law →
      let m := (A.fibre v x).law
      A.t^2 * ((∫ y, A.entropyLoss φ v D H x S y ∂m) +
        d.margin * ∫ y, A.dissipation φ v x y ∂m) ≤
        C * (∫ y, d.source A.t x S m y ∂m) + K * (∫ y, P.R (A.t,y) ∂m) := by
  obtain ⟨C,hC,h⟩ := H.local_dissipation (B := B)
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
  have h₁ := (A.loss_integral φ v hg H S).1
  have h₂ := f.integrable_slow (A.gradient_slow φ v B H x).2.2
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

theorem Bounds.entropy_dissipation (B : Bounds P D) (H : Target d) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → InteriorTest d),
      A.test = (fun i => (φ i).bounded) → ∀ (v : ι → ℝ) (x S : ℝ),
      B.Good A.t x → |H.ax (A.t,x)| ≤ H.K → B.OnSection A.t x (A.fibre v x).law →
      let m := (A.fibre v x).law
      2*A.t*(A.fibre v x).entropy + A.t^2 * (∫ y, A.entropyLoss φ v D H x S y ∂m) +
        d.margin/2 * A.t^2 * (∫ y, A.dissipation φ v x y ∂m) ≤
        C * (∫ y, d.source A.t x S m y ∂m) + K * (∫ y, P.R (A.t,y) ∂m) := by
  obtain ⟨C,K,hC,hK,h⟩ := B.fibre_dissipation H
  obtain ⟨M,hM,he⟩ := B.entropy_cost (half_pos d.margin_pos)
  refine ⟨C,K+M,hC,add_pos hK hM,?_⟩
  intro ι _ A φ hφ v x S hg hx hl m
  let f := A.fibre v x
  obtain ⟨_,hy,hd⟩ := A.gradient_slow φ v B H x
  have hi := integral_mono (f.integrable_slow hy.sq) (f.integrable_slow hd)
    (fun y => le_add_of_nonneg_left (sq_nonneg (A.centeredGradient φ v x y)))
  have hp := mul_le_mul_of_nonneg_left hi (mul_nonneg (half_pos d.margin_pos).le (sq_nonneg A.t))
  have h₁ := he ι A φ hφ v x
  have h₂ := h ι A φ v x S hg hx hl
  change 2*A.t*f.entropy ≤ d.margin/2*A.t^2 *
    (∫ y, (A.factorGradient φ v x y)^2 ∂m) + M * (∫ y, P.R (A.t,y) ∂m) at h₁
  dsimp only [m,f] at *
  linarith only [hp,h₁,h₂]

end
end LSV.Interval
