import Foundations.Analysis.CompatibleObservationPackage

/-! Passing paired compatible observations through simultaneous bounded maps. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X Y X' Y' ι : Type*} {Z Z' : ι → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    [∀ i, NormedAddCommGroup (Z' i)] [∀ i, NormedSpace ℝ (Z' i)]
    {f : ∀ i, X →L[ℝ] Z i} {g : ∀ i, Y →L[ℝ] Z i}
    {f' : ∀ i, X' →L[ℝ] Z' i} {g' : ∀ i, Y' →L[ℝ] Z' i}

variable (A : X →L[ℝ] X') (B : Y →L[ℝ] Y') (L : ∀ i, Z i →L[ℝ] Z' i)
    (hf : ∀ i x, f' i (A x) = L i (f i x)) (hg : ∀ i y, g' i (B y) = L i (g i y))

/-- Two mappings preserve compatibility if the observations of both images use the same test map. -/
noncomputable def compatibleObservationPairsMap : compatibleObservationPairs f g →L[ℝ] compatibleObservationPairs f' g' :=
  ((A.prodMap B).comp (compatibleObservationPairs f g).subtypeL).codRestrict _ fun u => by
    apply (mem_compatibleObservationPairs_iff f' g' _).mpr
    intro i
    change f' i (A u.val.1) = g' i (B u.val.2)
    exact (hf i _).trans ((congrArg (L i) ((mem_compatibleObservationPairs_iff f g u.val).mp u.prop i)).trans
      (hg i _).symm)

/-- The compatible image has the two prescribed coordinates. -/
theorem compatibleObservationPairsMap_val (u : compatibleObservationPairs f g) :
    (compatibleObservationPairsMap A B L hf hg u).val = (A u.val.1,B u.val.2) := rfl

/-- A common operator budget for the two coordinates is a budget on compatible pairs. -/
theorem norm_compatibleObservationPairsMap_le {C : ℝ} (hC : 0 ≤ C) (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C) :
    ‖compatibleObservationPairsMap A B L hf hg‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  change ‖(A u.val.1,B u.val.2)‖ ≤ C*‖u.val‖
  rw [Prod.norm_def]
  exact max_le ((A.le_of_opNorm_le hA _).trans (mul_le_mul_of_nonneg_left (norm_fst_le u.val) hC))
    ((B.le_of_opNorm_le hB _).trans (mul_le_mul_of_nonneg_left (norm_snd_le u.val) hC))

end DufetelleMath.Analysis
