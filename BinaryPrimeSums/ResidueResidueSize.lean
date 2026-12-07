/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.ResidueWitness
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

open Polynomial
namespace BinaryPrimeSums.ResidueClasses
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- A nonzero polynomial quotient has the expected cardinality, including the unit modulus. -/
theorem natCard_residue (M : Poly K) (hM : M ≠ 0) :
    Nat.card (Residue K M) = (Fintype.card K)^M.natDegree := by
  let e : Residue K M ≃ (Fin M.natDegree → K) :=
    (AdjoinRoot.powerBasisAux hM).equivFun.toEquiv
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- The unit residue group is finite for every nonzero polynomial modulus. -/
@[instance_reducible] def unitClassFintype (M : Poly K) (hM : M ≠ 0) : Fintype (UnitClass M) := by
  let e : Residue K M ≃ (Fin M.natDegree → K) :=
    (AdjoinRoot.powerBasisAux hM).equivFun.toEquiv
  letI : Finite (Residue K M) := Finite.of_injective e e.injective
  letI : Finite (UnitClass M) :=
    Finite.of_injective (fun u : UnitClass M => u.toMul.val) (fun _ _ h => Units.ext h)
  exact Fintype.ofFinite _

theorem groupSize_le (M : Poly K) [Fintype (UnitClass M)] (hM : M ≠ 0) :
    groupSize M ≤ (Fintype.card K : ℝ)^M.natDegree := by
  let e : Residue K M ≃ (Fin M.natDegree → K) :=
    (AdjoinRoot.powerBasisAux hM).equivFun.toEquiv
  letI : Finite (Residue K M) := Finite.of_injective e e.injective
  have h := Nat.card_le_card_of_injective (fun u : UnitClass M => u.toMul.val)
    (fun _ _ h => show Additive.toMul _ = Additive.toMul _ from Units.ext h)
  rw [natCard_residue M hM, Nat.card_eq_fintype_card] at h
  exact_mod_cast h

theorem admissible_card_eq_natCard (M : Poly K) [Fintype (UnitClass M)] (A : Poly K) :
    (admissible M A).card =
      Nat.card {u : (Residue K M)ˣ // IsUnit (residueMap M A - u.val)} := by
  classical
  let e : {u : UnitClass M // u ∈ admissible M A} ≃
      {u : (Residue K M)ˣ // IsUnit (residueMap M A - u.val)} :=
    { toFun := fun u => ⟨u.val.toMul, (Finset.mem_filter.mp u.property).2⟩
      invFun := fun u => ⟨Additive.ofMul u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

#print axioms natCard_residue
#print axioms groupSize_le
#print axioms admissible_card_eq_natCard

end
end BinaryPrimeSums.ResidueClasses
