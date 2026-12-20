import DufetelleMath.MathematicalFinance.CompactDupireSurface

/-! An exact quadratic remainder for the compact Dupire surface. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The perturbed curvature remains above half of the uniform reference margin. -/
theorem compactDupireSurface_curvature_margin (Γ : E →L[ℝ] C(X,ℝ)) (u v : E)
    {m : ℝ} (hΓ : ∀ x, m ≤ Γ u x) (hv : ‖Γ v‖ ≤ m/2) (x : X) : m/2 ≤ Γ (u+v) x := by
  have h := (Γ v).neg_norm_le_apply x
  rw [map_add,ContinuousMap.add_apply]
  linarith only [h,hΓ x,hv]

/-- The exact nonlinear surface increment equals its differential times
the ratio of the reference curvature to the perturbed curvature. -/
theorem compactDupireSurface_increment (K : C(X,ℝ)) (T Γ : E →L[ℝ] C(X,ℝ)) (u v : E)
    {m : ℝ} (hm : 0 < m) (hK : ∀ x, 0 < K x) (hΓ : ∀ x, m ≤ Γ u x) (hv : ‖Γ v‖ ≤ m/2) (x : X) :
    compactDupireSurface K T Γ (u+v) x-compactDupireSurface K T Γ u x =
      (Γ u x/Γ (u+v) x) * fderiv ℝ (compactDupireSurface K T Γ) u v x := by
  have h₀ x : 0 < Γ u x := hm.trans_le (hΓ x)
  have h₁ x : 0 < Γ (u+v) x := (half_pos hm).trans_le (compactDupireSurface_curvature_margin Γ u v hΓ hv x)
  rw [fderiv_compactDupireSurface_apply K T Γ u v hK h₀,
    compactDupireSurface_apply K T Γ (u+v) (fun x => (hK x).ne') (fun x => (h₁ x).ne'),
    compactDupireSurface_apply K T Γ u (fun x => (hK x).ne') (fun x => (h₀ x).ne')]
  have hn : Γ u x+Γ v x ≠ 0 := by
    simpa only [map_add,ContinuousMap.add_apply] using (h₁ x).ne'
  simp only [dupireVarianceFromJets,map_add,ContinuousMap.add_apply]
  field_simp [(hK x).ne',(h₀ x).ne',hn]
  ring

/-- The whole surface remainder has a quadratic bound in the input norm,
with an explicit constant from the curvature margin and the two linear maps. -/
theorem norm_compactDupireSurface_remainder_le (K : C(X,ℝ)) (T Γ : E →L[ℝ] C(X,ℝ)) (u v : E)
    {m : ℝ} (hm : 0 < m) (hK : ∀ x, 0 < K x) (hΓ : ∀ x, m ≤ Γ u x) (hv : ‖Γ v‖ ≤ m/2) :
    ‖compactDupireSurface K T Γ (u+v)-compactDupireSurface K T Γ u-
      fderiv ℝ (compactDupireSurface K T Γ) u v‖ ≤
        (2/m)*‖Γ‖*‖fderiv ℝ (compactDupireSurface K T Γ) u‖*‖v‖^2 := by
  let F := compactDupireSurface K T Γ
  let A := fderiv ℝ F u
  let R := F (u+v)-F u-A v
  have hB : 0 ≤ (2/m)*‖Γ‖*‖A‖*‖v‖^2 := by positivity
  apply (R.norm_le hB).mpr
  intro x
  have hx := compactDupireSurface_increment K T Γ u v hm hK hΓ hv x
  have hd : m/2 ≤ Γ (u+v) x := compactDupireSurface_curvature_margin Γ u v hΓ hv x
  have hPos : 0 < Γ (u+v) x := (half_pos hm).trans_le hd
  have hR : R x = -(Γ v x/Γ (u+v) x)*A v x := by
    change F (u+v) x-F u x-A v x = _
    have he : Γ (u+v) x = Γ u x+Γ v x := by rw [map_add,ContinuousMap.add_apply]
    rw [hx]
    change (Γ u x/Γ (u+v) x)*A v x-A v x = _
    have heq : Γ u x/Γ (u+v) x-1 = -(Γ v x/Γ (u+v) x) := by
      have hn : Γ u x+Γ v x ≠ 0 := he ▸ hPos.ne'
      rw [he]
      field_simp [hn]
      ring
    calc
      _ = (Γ u x/Γ (u+v) x-1)*A v x := by ring
      _ = _ := congrArg (·*A v x) heq
  have hFactor : ‖Γ v x/Γ (u+v) x‖ ≤ (2/m)*(‖Γ‖*‖v‖) := by
    rw [norm_div,Real.norm_of_nonneg hPos.le]
    have hV : ‖Γ v x‖ ≤ ‖Γ‖*‖v‖ := ((Γ v).norm_coe_le_norm x).trans (Γ.le_opNorm v)
    calc
      _ ≤ (‖Γ‖*‖v‖)/(m/2) := div_le_div₀ (by positivity) hV (half_pos hm) hd
      _ = _ := by ring
  calc
    ‖R x‖ = ‖Γ v x/Γ (u+v) x‖*‖A v x‖ := by rw [hR,norm_mul,norm_neg]
    _ ≤ ((2/m)*(‖Γ‖*‖v‖))*(‖A‖*‖v‖) :=
      mul_le_mul hFactor (((A v).norm_coe_le_norm x).trans (A.le_opNorm v)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end DufetelleMath.MathematicalFinance
