/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicFourierGraphTruncation
import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra

/-! A restriction between orders is an isomorphism on the same finite set of Fourier modes. -/

open LSV

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev H (x y : ℝ) (s : ℕ) := periodicSobolevHn x y s
private abbrev Freq := Fin 2 → ℤ
private abbrev V {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ) (S : Finset Freq) :=
  periodicSobolevFourierTrial hx hy s S

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem periodicSobolevFourierTrial_map_restrict {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r s : ℕ} (hrs : r ≤ s) (S : Finset Freq) :
    (V hx hy s S).map (periodicSobolevHnRestrict x y hrs).toLinearMap = V hx hy r S := by
  let J := periodicSobolevHnRestrict x y hrs
  ext u
  constructor
  · rintro ⟨v, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, (periodicSobolevHnRestrict_on_smooth x y hrs _).symm⟩
  · rintro ⟨c,rfl⟩
    refine ⟨_, ⟨c,rfl⟩, ?_⟩
    exact periodicSobolevHnRestrict_on_smooth x y hrs _

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- Sobolev restriction between spaces of the same finite set of Fourier
polynomials is a continuous linear equivalence. -/
def periodicSobolevFourierTrialRestrictEquiv {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r s : ℕ} (hrs : r ≤ s) (S : Finset Freq) :
    ↥(V hx hy s S) ≃L[ℝ] ↥(V hx hy r S) := by
  let J := periodicSobolevHnRestrict x y hrs
  let A : ↥(V hx hy s S) →L[ℝ] ↥(V hx hy r S) :=
    (J.comp (V hx hy s S).subtypeL).codRestrict _ (fun z => by
      rw [← periodicSobolevFourierTrial_map_restrict hx hy hrs S]
      exact ⟨z.val,z.prop,rfl⟩)
  have hinj : Function.Injective A := by
    intro u v h
    apply Subtype.ext
    exact periodicSobolevHnRestrict_injective hx hy hrs (congrArg Subtype.val h)
  have hsurj : Function.Surjective A := by
    intro u
    have hu : u.val ∈ (V hx hy s S).map (periodicSobolevHnRestrict x y hrs).toLinearMap := by
      simpa only [periodicSobolevFourierTrial_map_restrict hx hy hrs S] using u.prop
    obtain ⟨v,hv,he⟩ := hu
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩
  let E := ↥(V hx hy s S)
  let F := ↥(V hx hy r S)
  let _ : FiniteDimensional ℝ E := finiteDimensional_periodicSobolevFourierTrial hx hy s S
  let L : E ≃ₗ[ℝ] F := LinearEquiv.ofBijective A.toLinearMap ⟨hinj,hsurj⟩
  exact LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := E) (F := F) L

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 110000 in
theorem periodicSobolevFourierTrialRestrictEquiv_apply {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r s : ℕ} (hrs : r ≤ s) (S : Finset Freq) (z : V hx hy s S) :
    (periodicSobolevFourierTrialRestrictEquiv hx hy hrs S z).val =
      periodicSobolevHnRestrict x y hrs z.val := rfl

end
end DufetelleMath.MathematicalFinance
