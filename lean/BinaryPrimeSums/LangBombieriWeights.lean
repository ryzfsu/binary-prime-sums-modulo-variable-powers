/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangTowerWeightCount

/-!
# Weight estimates for the Lang tower
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor.Bombieri

noncomputable section

abbrev Digit (q m : ℕ) := Fin (q - 1) × (Fin m → Fin q)

def weight (q m : ℕ) (i : ℕ × Digit q m) : ℕ :=
  langRank q m * i.1 + langBasisWeight q m i.2.1 i.2.2

def weightIndices (q m D : ℕ) : Finset (ℕ × Digit q m) := by
  classical
  exact ((Finset.range (D + 1)).product Finset.univ).filter (fun i => weight q m i ≤ D)

variable (q m : ℕ) (hq : 2 ≤ q)

include hq in
/-- A2. Weight index separation and dimensions of the truncations. -/
theorem weight_injective : Function.Injective (weight q m) :=
  langMonomialWeight_injective hq

include hq in
theorem weightIndices_bounds (W0 D : ℕ)
    (hW : ∀ i : Digit q m, langBasisWeight q m i.1 i.2 ≤ W0) :
    D - W0 ≤ (weightIndices q m D).card ∧ (weightIndices q m D).card ≤ D + 1 := by
  classical
  have hmax : (Finset.univ.sup (fun i : Digit q m => langBasisWeight q m i.1 i.2)) ≤ W0 :=
    Finset.sup_le (fun i _ => hW i)
  obtain ⟨hl, hu⟩ := langWeight_count_bounds (m := m) hq D
  exact ⟨(Nat.sub_le_sub_left hmax D).trans hl, hu⟩

#print axioms weightIndices_bounds

end
end BinaryPrimeSums.LangTorsor.Bombieri
