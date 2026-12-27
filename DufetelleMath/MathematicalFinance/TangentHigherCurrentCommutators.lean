/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentHigherSobolevCurrents

/-! First-order commutators for the two periodic physical tangent currents. -/

namespace DufetelleMath.MathematicalFinance

noncomputable section

local notation "H" => periodicSobolevHn 1 1

private def assembleCurrents (n : ℕ) (T S E B : H (n + 1) →L[ℝ] H (n + 1)) :
    H (n + 1) →L[ℝ] H n × H n :=
  let X := periodicSobolevHnDx 1 1 n
  let Y := periodicSobolevHnDy 1 1 n
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ n)
  ((1 / 2 : ℝ) • (X.comp T + R.comp T) + Y.comp S).prod
    ((1 / 2 : ℝ) • Y.comp E - R.comp B)

private def momentFromMultipliers (n : ℕ) (M : Fin 6 → H n →L[ℝ] H n) : H n →L[ℝ] H n :=
  (M 1).comp ((periodicHigherFibreProjection n).comp (M 2))

/-- The physical currents at every nonnegative output order, including
the `L²` currents for an `H¹` input in the weak form. -/
def periodicTangentCurrentsFromMultipliers (n : ℕ)
    (M : Fin 6 → H (n + 1) →L[ℝ] H (n + 1)) : H (n + 1) →L[ℝ] H n × H n :=
  let I := ContinuousLinearMap.id ℝ (H (n + 1))
  let K := momentFromMultipliers (n + 1) M
  assembleCurrents n ((M 0).comp (I - K)) ((M 3).comp (I - (1 / 2 : ℝ) • K)) (M 4) (M 5)

theorem periodicTangentCurrentsFromMultipliers_succ (s : ℕ)
    (M : Fin 6 → H (s + 2) →L[ℝ] H (s + 2)) :
    periodicTangentCurrentsFromMultipliers (s + 1) M = tangentHigherCurrentsFromMultipliers s M := rfl

private def momentCommutator (n : ℕ) (M G : Fin 6 → H n →L[ℝ] H n) : H n →L[ℝ] H n :=
  let P := periodicHigherFibreProjection n
  (G 1).comp (P.comp (M 2)) + (M 1).comp (P.comp (G 2))

/-- The current commutator on the restricted input. The six residual
multipliers are multiplication by the first derivatives of the six
physical coefficients. -/
def periodicTangentCurrentCommutatorFromMultipliers (n : ℕ)
    (M G : Fin 6 → H (n + 1) →L[ℝ] H (n + 1)) : H (n + 1) →L[ℝ] H n × H n :=
  let I := ContinuousLinearMap.id ℝ (H (n + 1))
  let K := momentFromMultipliers (n + 1) M
  let J := momentCommutator (n + 1) M G
  let T := (G 0).comp (I - K) - (M 0).comp J
  let S := (G 3).comp (I - (1 / 2 : ℝ) • K) - (1 / 2 : ℝ) • (M 3).comp J
  assembleCurrents n T S (G 4) (G 5)

private theorem derivative_comp_corrected_profile {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D R : U →L[ℝ] V)
    (A K : U →L[ℝ] U) (a k da dk : V →L[ℝ] V) (c : ℝ)
    (hA : ∀ u, D (A u) = a (D u) + da (R u))
    (hK : ∀ u, D (K u) = k (D u) + dk (R u))
    (hR : ∀ u, R (K u) = k (R u)) (u : U) :
    D (A (u - c • K u)) = a (D u - c • k (D u)) +
      (da.comp (ContinuousLinearMap.id ℝ V - c • k) - c • a.comp dk) (R u) := by
  have eD : D (u - c • K u) = D u - c • (k (D u) + dk (R u)) := by
    rw [map_sub, map_smul, hK]
  have eR : R (u - c • K u) = R u - c • k (R u) := by
    rw [map_sub, map_smul, hR]
  rw [hA, eD, eR]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_sub, map_smul, map_add, smul_add]
  abel

private theorem currentAssembly_derivative (n : ℕ)
    (D : H (n + 2) →L[ℝ] H (n + 1)) (d : H (n + 1) →L[ℝ] H n)
    (P : H (n + 2) →L[ℝ] H (n + 1))
    (hcX : ∀ v, d (periodicSobolevHnDx 1 1 (n + 1) v) = periodicSobolevHnDx 1 1 n (D v))
    (hcY : ∀ v, d (periodicSobolevHnDy 1 1 (n + 1) v) = periodicSobolevHnDy 1 1 n (D v))
    (hcR : ∀ v, d (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)) v) =
      periodicSobolevHnRestrict 1 1 (Nat.le_succ n) (D v))
    (T S E B : H (n + 2) →L[ℝ] H (n + 2))
    (t s e b t' s' e' b' : H (n + 1) →L[ℝ] H (n + 1))
    (u : H (n + 2))
    (hT : D (T u) = t (D u) + t' (P u))
    (hS : D (S u) = s (D u) + s' (P u))
    (hE : D (E u) = e (D u) + e' (P u))
    (hB : D (B u) = b (D u) + b' (P u)) :
    let U := assembleCurrents (n + 1) T S E B u
    (d U.1, d U.2) = assembleCurrents n t s e b (D u) + assembleCurrents n t' s' e' b' (P u) := by
  let X := periodicSobolevHnDx 1 1 n
  let Y := periodicSobolevHnDy 1 1 n
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ n)
  apply Prod.ext
  · change d ((1 / 2 : ℝ) • (periodicSobolevHnDx 1 1 (n + 1) (T u) +
        periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)) (T u)) +
        periodicSobolevHnDy 1 1 (n + 1) (S u)) =
      (1 / 2 : ℝ) • (X (t (D u)) + R (t (D u))) + Y (s (D u)) +
        ((1 / 2 : ℝ) • (X (t' (P u)) + R (t' (P u))) + Y (s' (P u)))
    simp only [map_add, map_smul, hcX, hcY, hcR, hT, hS, X, Y, R, smul_add]
    abel
  · change d ((1 / 2 : ℝ) • periodicSobolevHnDy 1 1 (n + 1) (E u) -
        periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)) (B u)) =
      (1 / 2 : ℝ) • Y (e (D u)) - R (b (D u)) +
        ((1 / 2 : ℝ) • Y (e' (P u)) - R (b' (P u)))
    simp only [map_sub, map_smul, hcY, hcR, hE, hB, Y, R, map_add, smul_add]
    abel

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem periodicTangentCurrentCommutatorFromMultipliers_spec (n : ℕ)
    (D : H (n + 2) →L[ℝ] H (n + 1)) (d : H (n + 1) →L[ℝ] H n)
    (hcX : ∀ v, d (periodicSobolevHnDx 1 1 (n + 1) v) = periodicSobolevHnDx 1 1 n (D v))
    (hcY : ∀ v, d (periodicSobolevHnDy 1 1 (n + 1) v) = periodicSobolevHnDy 1 1 n (D v))
    (hcR : ∀ v, d (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)) v) =
      periodicSobolevHnRestrict 1 1 (Nat.le_succ n) (D v))
    (M : Fin 6 → H (n + 2) →L[ℝ] H (n + 2))
    (N G : Fin 6 → H (n + 1) →L[ℝ] H (n + 1))
    (hM : ∀ i u, D (M i u) = N i (D u) + G i (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)) u))
    (hK : ∀ u, D (momentFromMultipliers (n + 2) M u) = momentFromMultipliers (n + 1) N (D u) +
      momentCommutator (n + 1) N G (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)) u))
    (hR : ∀ u, periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)) (momentFromMultipliers (n + 2) M u) =
      momentFromMultipliers (n + 1) N (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)) u))
    (u : H (n + 2)) :
    let U := periodicTangentCurrentsFromMultipliers (n + 1) M u
    (d U.1, d U.2) - periodicTangentCurrentsFromMultipliers n N (D u) =
      periodicTangentCurrentCommutatorFromMultipliers n N G
        (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)) u) := by
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1))
  let I := ContinuousLinearMap.id ℝ (H (n + 2))
  let J := ContinuousLinearMap.id ℝ (H (n + 1))
  let K := momentFromMultipliers (n + 2) M
  let k := momentFromMultipliers (n + 1) N
  let dk := momentCommutator (n + 1) N G
  let T := (M 0).comp (I - K)
  let t := (N 0).comp (J - k)
  let t' := (G 0).comp (J - k) - (N 0).comp dk
  let S := (M 3).comp (I - (1 / 2 : ℝ) • K)
  let s := (N 3).comp (J - (1 / 2 : ℝ) • k)
  let s' := (G 3).comp (J - (1 / 2 : ℝ) • k) - (1 / 2 : ℝ) • (N 3).comp dk
  have eT : D (T u) = t (D u) + t' (R u) := by
    simpa only [one_smul, T, t, t', I, J, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, sub_apply, smul_apply] using
      derivative_comp_corrected_profile D R (M 0) K (N 0) k (G 0) dk 1 (hM 0) hK hR u
  have eS : D (S u) = s (D u) + s' (R u) := by
    exact derivative_comp_corrected_profile D R (M 3) K (N 3) k (G 3) dk (1 / 2) (hM 3) hK hR u
  have e := currentAssembly_derivative n D d R hcX hcY hcR T S (M 4) (M 5)
    t s (N 4) (N 5) t' s' (G 4) (G 5) u eT eS (hM 4 u) (hM 5 u)
  have he : (d (periodicTangentCurrentsFromMultipliers (n + 1) M u).1,
      d (periodicTangentCurrentsFromMultipliers (n + 1) M u).2) =
      periodicTangentCurrentsFromMultipliers n N (D u) +
        periodicTangentCurrentCommutatorFromMultipliers n N G (R u) := e
  exact sub_eq_iff_eq_add'.mpr he

private theorem momentFromMultipliers_restrict (k : ℕ)
    (M : Fin 6 → H (k + 1) →L[ℝ] H (k + 1)) (N : Fin 6 → H k →L[ℝ] H k)
    (hR : ∀ i, (periodicSobolevHnRestrict 1 1 (Nat.le_succ k)).comp (M i) =
      (N i).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ k)))
    (u : H (k + 1)) :
    periodicSobolevHnRestrict 1 1 (Nat.le_succ k) (momentFromMultipliers (k + 1) M u) =
      momentFromMultipliers k N (periodicSobolevHnRestrict 1 1 (Nat.le_succ k) u) := by
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ k)
  let P := periodicHigherFibreProjection (k + 1)
  let p := periodicHigherFibreProjection k
  have hr (i : Fin 6) (v : H (k + 1)) : R (M i v) = N i (R v) := DFunLike.congr_fun (hR i) v
  have hp (v : H (k + 1)) : R (P v) = p (R v) :=
    DFunLike.congr_fun (periodicHigherFibreProjection_commutes_restrict (Nat.le_succ k)) v
  change R (M 1 (P (M 2 u))) = N 1 (p (N 2 (R u)))
  rw [hr, hp, hr]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2800000 in
/-- Price differentiation of the two physical currents gives the
currents of the differentiated field plus the coefficient commutator. -/
theorem periodicTangentCurrent_dx_commutator (n : ℕ)
    (M : Fin 6 → H (n + 2) →L[ℝ] H (n + 2))
    (N G : Fin 6 → H (n + 1) →L[ℝ] H (n + 1))
    (hM : ∀ i, (periodicSobolevHnDx 1 1 (n + 1)).comp (M i) =
      (N i).comp (periodicSobolevHnDx 1 1 (n + 1)) +
        (G i).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1))))
    (hR : ∀ i, (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1))).comp (M i) =
      (N i).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)))) (u : H (n + 2)) :
    let U := periodicTangentCurrentsFromMultipliers (n + 1) M u
    let D := periodicSobolevHnDx 1 1
    (D n U.1, D n U.2) - periodicTangentCurrentsFromMultipliers n N (D (n + 1) u) =
      periodicTangentCurrentCommutatorFromMultipliers n N G
        (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)) u) := by
  let D := periodicSobolevHnDx 1 1
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1))
  have hk (v : H (n + 2)) :
      D (n + 1) (momentFromMultipliers (n + 2) M v) - momentFromMultipliers (n + 1) N (D (n + 1) v) =
        momentCommutator (n + 1) N G (R v) :=
    DFunLike.congr_fun (periodicHigherSeparatedFibre_dx_commutator (n + 1)
      (M 1) (M 2) (N 1) (N 2) (G 1) (G 2) (hM 1) (hM 2) (hR 2)) v
  apply periodicTangentCurrentCommutatorFromMultipliers_spec n (D (n + 1)) (D n)
  · intro v
    rfl
  · intro v
    exact DFunLike.congr_fun (periodicSobolevHnDx_comp_dy 1 1 n) v
  · intro v
    exact DFunLike.congr_fun (periodicSobolevHnDx_comp_restrict 1 1 (Nat.le_succ n)) v
  · exact fun i v => DFunLike.congr_fun (hM i) v
  · exact fun v => sub_eq_iff_eq_add'.mp (hk v)
  · exact momentFromMultipliers_restrict (n + 1) M N hR

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2800000 in
/-- Factor differentiation of the two physical currents gives the
currents of the differentiated field plus the coefficient commutator. -/
theorem periodicTangentCurrent_dy_commutator (n : ℕ)
    (M : Fin 6 → H (n + 2) →L[ℝ] H (n + 2))
    (N G : Fin 6 → H (n + 1) →L[ℝ] H (n + 1))
    (hM : ∀ i, (periodicSobolevHnDy 1 1 (n + 1)).comp (M i) =
      (N i).comp (periodicSobolevHnDy 1 1 (n + 1)) +
        (G i).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1))))
    (hR : ∀ i, (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1))).comp (M i) =
      (N i).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)))) (u : H (n + 2)) :
    let U := periodicTangentCurrentsFromMultipliers (n + 1) M u
    let D := periodicSobolevHnDy 1 1
    (D n U.1, D n U.2) - periodicTangentCurrentsFromMultipliers n N (D (n + 1) u) =
      periodicTangentCurrentCommutatorFromMultipliers n N G
        (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)) u) := by
  let D := periodicSobolevHnDy 1 1
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1))
  have hk (v : H (n + 2)) :
      D (n + 1) (momentFromMultipliers (n + 2) M v) - momentFromMultipliers (n + 1) N (D (n + 1) v) =
        momentCommutator (n + 1) N G (R v) :=
    DFunLike.congr_fun (periodicHigherSeparatedFibre_dy_commutator (n + 1)
      (M 1) (M 2) (N 1) (N 2) (G 1) (G 2) (hM 1) (hM 2) (hR 2)) v
  apply periodicTangentCurrentCommutatorFromMultipliers_spec n (D (n + 1)) (D n)
  · intro v
    exact DFunLike.congr_fun (periodicSobolevHnDx_comp_dy 1 1 n).symm v
  · intro v
    rfl
  · intro v
    exact DFunLike.congr_fun (periodicSobolevHnDy_comp_restrict 1 1 (Nat.le_succ n)) v
  · exact fun i v => DFunLike.congr_fun (hM i) v
  · exact fun v => sub_eq_iff_eq_add'.mp (hk v)
  · exact momentFromMultipliers_restrict (n + 1) M N hR


/-- Apply the negative divergence to the current commutator. This map
requires two derivatives of the restricted value field. -/
def periodicTangentSpatialCommutatorFromMultipliers (s : ℕ)
    (N G : Fin 6 → H (s + 2) →L[ℝ] H (s + 2)) : H (s + 2) →L[ℝ] H s :=
  let X := periodicSobolevHnDx 1 1 s
  let Y := periodicSobolevHnDy 1 1 s
  let F := ContinuousLinearMap.fst ℝ (H (s + 1)) (H (s + 1))
  let G' := ContinuousLinearMap.snd ℝ (H (s + 1)) (H (s + 1))
  (-(X.comp F + Y.comp G')).comp (periodicTangentCurrentCommutatorFromMultipliers (s + 1) N G)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem periodicTangentSpatialCommutatorFromMultipliers_spec (s : ℕ)
    (D : ∀ n : ℕ, H (n + 1) →L[ℝ] H n)
    (hcX : ∀ v, D s (periodicSobolevHnDx 1 1 (s + 1) v) =
      periodicSobolevHnDx 1 1 s (D (s + 1) v))
    (hcY : ∀ v, D s (periodicSobolevHnDy 1 1 (s + 1) v) =
      periodicSobolevHnDy 1 1 s (D (s + 1) v))
    (M : Fin 6 → H (s + 3) →L[ℝ] H (s + 3))
    (N G : Fin 6 → H (s + 2) →L[ℝ] H (s + 2)) (u : H (s + 3))
    (hflux :
      let U := periodicTangentCurrentsFromMultipliers (s + 2) M u
      (D (s + 1) U.1, D (s + 1) U.2) - periodicTangentCurrentsFromMultipliers (s + 1) N (D (s + 2) u) =
        periodicTangentCurrentCommutatorFromMultipliers (s + 1) N G
          (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2)) u)) :
    D s (tangentHigherSpatialOperatorFromMultipliers (s + 1) M u) -
      tangentHigherSpatialOperatorFromMultipliers s N (D (s + 2) u) =
        periodicTangentSpatialCommutatorFromMultipliers s N G
          (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2)) u) := by
  let X := periodicSobolevHnDx 1 1
  let Y := periodicSobolevHnDy 1 1
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2))
  let C := periodicTangentCurrentCommutatorFromMultipliers (s + 1) N G
  let U := tangentHigherCurrentsFromMultipliers (s + 1) M u
  let V := tangentHigherCurrentsFromMultipliers s N (D (s + 2) u)
  have ex : D (s + 1) U.1 - V.1 = (C (R u)).1 :=
    congrArg Prod.fst hflux
  have ey : D (s + 1) U.2 - V.2 = (C (R u)).2 :=
    congrArg Prod.snd hflux
  change D s (-(X (s + 1) U.1 + Y (s + 1) U.2)) - (-(X s V.1 + Y s V.2)) =
    -(X s (C (R u)).1 + Y s (C (R u)).2)
  rw [map_neg, map_add, hcX, hcY, ← ex, ← ey, map_sub, map_sub]
  abel

/-- The price commutator of the full negative generator factors through
restriction to two derivatives above the output Sobolev order. -/
theorem periodicTangentSpatialOperator_dx_commutator (s : ℕ)
    (M : Fin 6 → H (s + 3) →L[ℝ] H (s + 3))
    (N G : Fin 6 → H (s + 2) →L[ℝ] H (s + 2))
    (hM : ∀ i, (periodicSobolevHnDx 1 1 (s + 2)).comp (M i) =
      (N i).comp (periodicSobolevHnDx 1 1 (s + 2)) +
        (G i).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2))))
    (hR : ∀ i, (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2))).comp (M i) =
      (N i).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2)))) (u : H (s + 3)) :
    let D := periodicSobolevHnDx 1 1
    D s (tangentHigherSpatialOperatorFromMultipliers (s + 1) M u) -
      tangentHigherSpatialOperatorFromMultipliers s N (D (s + 2) u) =
        periodicTangentSpatialCommutatorFromMultipliers s N G
          (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2)) u) :=
  periodicTangentSpatialCommutatorFromMultipliers_spec s (periodicSobolevHnDx 1 1)
    (fun _ => rfl) (DFunLike.congr_fun (periodicSobolevHnDx_comp_dy 1 1 s))
    M N G u (periodicTangentCurrent_dx_commutator (s + 1) M N G hM hR u)

/-- The factor commutator of the full negative generator factors through
restriction to two derivatives above the output Sobolev order. -/
theorem periodicTangentSpatialOperator_dy_commutator (s : ℕ)
    (M : Fin 6 → H (s + 3) →L[ℝ] H (s + 3))
    (N G : Fin 6 → H (s + 2) →L[ℝ] H (s + 2))
    (hM : ∀ i, (periodicSobolevHnDy 1 1 (s + 2)).comp (M i) =
      (N i).comp (periodicSobolevHnDy 1 1 (s + 2)) +
        (G i).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2))))
    (hR : ∀ i, (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2))).comp (M i) =
      (N i).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2)))) (u : H (s + 3)) :
    let D := periodicSobolevHnDy 1 1
    D s (tangentHigherSpatialOperatorFromMultipliers (s + 1) M u) -
      tangentHigherSpatialOperatorFromMultipliers s N (D (s + 2) u) =
        periodicTangentSpatialCommutatorFromMultipliers s N G
          (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2)) u) :=
  periodicTangentSpatialCommutatorFromMultipliers_spec s (periodicSobolevHnDy 1 1)
    (DFunLike.congr_fun (periodicSobolevHnDx_comp_dy 1 1 s).symm) (fun _ => rfl)
    M N G u (periodicTangentCurrent_dy_commutator (s + 1) M N G hM hR u)


set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2800000 in
/-- Removing the top current derivatives agrees with first restricting the
value field and using the multipliers at the lower order. -/
theorem periodicTangentCurrentsFromMultipliers_restrict (n : ℕ)
    (M : Fin 6 → H (n + 2) →L[ℝ] H (n + 2)) (N : Fin 6 → H (n + 1) →L[ℝ] H (n + 1))
    (hR : ∀ i, (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1))).comp (M i) =
      (N i).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)))) (u : H (n + 2)) :
    let U := periodicTangentCurrentsFromMultipliers (n + 1) M u
    let r := periodicSobolevHnRestrict 1 1 (Nat.le_succ n)
    (r U.1, r U.2) =
      periodicTangentCurrentsFromMultipliers n N (periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1)) u) := by
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (n + 1))
  let r := periodicSobolevHnRestrict 1 1 (Nat.le_succ n)
  let X := periodicSobolevHnDx 1 1
  let Y := periodicSobolevHnDy 1 1
  let K := momentFromMultipliers (n + 2) M
  let k := momentFromMultipliers (n + 1) N
  let T := M 0 (u - K u)
  let S := M 3 (u - (1 / 2 : ℝ) • K u)
  let t := N 0 (R u - k (R u))
  let s := N 3 (R u - (1 / 2 : ℝ) • k (R u))
  have er (i : Fin 6) (v : H (n + 2)) : R (M i v) = N i (R v) := DFunLike.congr_fun (hR i) v
  have ek : R (K u) = k (R u) := momentFromMultipliers_restrict (n + 1) M N hR u
  have et : R T = t := by
    change R (M 0 (u - K u)) = t
    rw [er,map_sub,ek]
  have es : R S = s := by
    change R (M 3 (u - (1 / 2 : ℝ) • K u)) = s
    rw [er,map_sub,map_smul,ek]
  have ex (v : H (n + 2)) : r (X (n + 1) v) = X n (R v) :=
    DFunLike.congr_fun (periodicSobolevHnDx_comp_restrict 1 1 (Nat.le_succ n)).symm v
  have ey (v : H (n + 2)) : r (Y (n + 1) v) = Y n (R v) :=
    DFunLike.congr_fun (periodicSobolevHnDy_comp_restrict 1 1 (Nat.le_succ n)).symm v
  apply Prod.ext
  · change r ((1 / 2 : ℝ) • (X (n + 1) T + R T) + Y (n + 1) S) =
      (1 / 2 : ℝ) • (X n t + r t) + Y n s
    simp only [map_add, map_smul, ex, ey, et, es]
  · change r ((1 / 2 : ℝ) • Y (n + 1) (M 4 u) - R (M 5 u)) =
      (1 / 2 : ℝ) • Y n (N 4 (R u)) - r (N 5 (R u))
    simp only [map_sub, map_smul, ey, er]

section ContinuousFamilies

local instance higherOperatorNorm (n m : ℕ) : NormedAddCommGroup (H n →L[ℝ] H m) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H n) (H m)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) inferInstance

private theorem continuous_assembleCurrents {P : Type*} [TopologicalSpace P] (n : ℕ)
    (T S E B : P → H (n + 1) →L[ℝ] H (n + 1))
    (hT : Continuous T) (hS : Continuous S) (hE : Continuous E) (hB : Continuous B) :
    Continuous (fun p => assembleCurrents n (T p) (S p) (E p) (B p)) := by
  let X := periodicSobolevHnDx 1 1 n
  let Y := periodicSobolevHnDy 1 1 n
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ n)
  have hcX : Continuous (fun p => X.comp (T p)) := continuous_const.clm_comp hT
  have hcR : Continuous (fun p => R.comp (T p)) := continuous_const.clm_comp hT
  have hcY : Continuous (fun p => Y.comp (S p)) := continuous_const.clm_comp hS
  have hp := ((hcX.add hcR).const_smul (1 / 2 : ℝ)).add hcY
  have he : Continuous (fun p => Y.comp (E p)) := continuous_const.clm_comp hE
  have hb : Continuous (fun p => R.comp (B p)) := continuous_const.clm_comp hB
  have hf := (he.const_smul (1 / 2 : ℝ)).sub hb
  let prod := ContinuousLinearMap.prodL (𝕜 := ℝ) (E := H (n + 1)) (F := H n) (G := H n) ℝ
  exact prod.continuous.comp (hp.prodMk hf)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
/-- Operator-norm continuity of the multipliers transfers to the current
commutators in the operator norm. -/
theorem continuous_periodicTangentCurrentCommutatorFromMultipliers {P : Type*} [TopologicalSpace P]
    (n : ℕ) (M G : P → Fin 6 → H (n + 1) →L[ℝ] H (n + 1))
    (hM : Continuous M) (hG : Continuous G) :
    Continuous (fun p => periodicTangentCurrentCommutatorFromMultipliers n (M p) (G p)) := by
  let I := ContinuousLinearMap.id ℝ (H (n + 1))
  let p := periodicHigherFibreProjection (n + 1)
  let K x := momentFromMultipliers (n + 1) (M x)
  let J x := momentCommutator (n + 1) (M x) (G x)
  have hm (i : Fin 6) : Continuous (fun x => M x i) := (continuous_apply i).comp hM
  have hg (i : Fin 6) : Continuous (fun x => G x i) := (continuous_apply i).comp hG
  have hm₂ : Continuous (fun x => p.comp (M x 2)) := continuous_const.clm_comp (hm 2)
  have hg₂ : Continuous (fun x => p.comp (G x 2)) := continuous_const.clm_comp (hg 2)
  have hK : Continuous K := (hm 1).clm_comp hm₂
  have hJ : Continuous J := ((hg 1).clm_comp hm₂).add ((hm 1).clm_comp hg₂)
  let T x := (G x 0).comp (I - K x) - (M x 0).comp (J x)
  let S x := (G x 3).comp (I - (1 / 2 : ℝ) • K x) - (1 / 2 : ℝ) • (M x 3).comp (J x)
  have hT : Continuous T :=
    ((hg 0).clm_comp (continuous_const.sub hK)).sub ((hm 0).clm_comp hJ)
  have hS : Continuous S :=
    ((hg 3).clm_comp (continuous_const.sub (hK.const_smul (1 / 2 : ℝ)))).sub
      (((hm 3).clm_comp hJ).const_smul (1 / 2 : ℝ))
  exact continuous_assembleCurrents n T S (fun x => G x 4) (fun x => G x 5) hT hS (hg 4) (hg 5)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2000000 in
/-- The order-two remainder in the strong generator commutator varies
continuously with the multipliers and their differentiated multipliers. -/
theorem continuous_periodicTangentSpatialCommutatorFromMultipliers {P : Type*} [TopologicalSpace P]
    (s : ℕ) (M G : P → Fin 6 → H (s + 2) →L[ℝ] H (s + 2))
    (hM : Continuous M) (hG : Continuous G) :
    Continuous (fun p => periodicTangentSpatialCommutatorFromMultipliers s (M p) (G p)) :=
  continuous_const.clm_comp (continuous_periodicTangentCurrentCommutatorFromMultipliers (s + 1) M G hM hG)

end ContinuousFamilies

end
end DufetelleMath.MathematicalFinance
