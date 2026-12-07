import Examples.ArchivedSPXDual.February0939
import Examples.ArchivedSPXDual.PhysicalWitness

/-! The original 2 February SPX autocall has an attained continuous-market upper bound. -/

namespace DufetelleMath.Examples.ArchivedSPXDual.ExactFebruaryPrice

open ArchivedSPXPrimal

open ArchivedSPXPrimal.February0939 (fixing0 fixing1)
open ArchivedSPXPrimal.February0939.Fixings01Autocall (highLaw highLaw_accepted high_price)
open ArchivedSPXDual.February0939.Fixings01Autocall (contract)

local instance (n : ℕ) : MeasurableSpace (Fin n) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩

/-- The achieved price belongs to the original physical martingale witness. -/
noncomputable def witness : FixingLaw fixing0 fixing1 (Fin 11 × Fin 25) :=
  FixingLaw.ofPathTree highLaw highLaw_accepted

theorem witness_price : witness.price contract = (9905782283 / 9506875000 : ℝ) := by
  have hp := FixingLaw.ofPathTree_price highLaw highLaw_accepted .autocall
    (by decide +kernel : 0 < fixing0.forward) (by decide +kernel : 0 < fixing1.forward)
  change witness.price contract = (highLaw.price ArchivedSPXPrimal.February0939.Fixings01Autocall.contract : ℝ) at hp
  rw [hp, high_price]
  norm_num

/-- Every physical martingale market law, on any measurable sample space, obeys the archived upper bound. -/
theorem upper_price {Ω : Type*} [MeasurableSpace Ω] (law : FixingLaw fixing0 fixing1 Ω) :
    law.price contract ≤ (9905782283 / 9506875000 : ℝ) := by
  have hb := ArchivedSPXDual.February0939.Fixings01Autocall.High.price_bound law
  simpa [ArchivedSPXDual.February0939.Fixings01Autocall.High.bound] using hb

/-- The supremum over continuous-price laws is attained by the original finite path list. -/
theorem exact_optimum :
    IsGreatest (Set.range (fun law : FixingLaw fixing0 fixing1 (Fin 11 × Fin 25) =>
      law.price contract)) (9905782283 / 9506875000 : ℝ) :=
  ⟨⟨witness, witness_price⟩, fun _ ⟨law, h⟩ => h ▸ upper_price law⟩

end DufetelleMath.Examples.ArchivedSPXDual.ExactFebruaryPrice
