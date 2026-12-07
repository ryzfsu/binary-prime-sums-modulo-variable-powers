/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangTower
public import BinaryPrimeSums.LangBombieriWeights

@[expose] public section

open Module Polynomial

namespace BinaryPrimeSums.LangTorsor

open scoped BigOperators

variable (F : Type*) [Field F] (q m : ℕ) (hq : 2 ≤ q)

/-- The weighted degree of a tower element, with bottom reserved for zero. -/
noncomputable def towerWeightedDegree (x : LangTower F q hq m) : WithBot ℕ := by
  classical
  let b := langMonomialBasis F q hq m
  exact (b.repr x).support.sup fun i => (Bombieri.weight q m i : WithBot ℕ)

theorem towerWeightedDegree_add_le (x y : LangTower F q hq m) :
    towerWeightedDegree F q m hq (x + y) ≤
      max (towerWeightedDegree F q m hq x) (towerWeightedDegree F q m hq y) := by
  classical
  unfold towerWeightedDegree
  let b := langMonomialBasis F q hq m
  apply Finset.sup_le
  intro i hi
  have hu : i ∈ (b.repr x).support ∪ (b.repr y).support := by
    rw [map_add] at hi
    exact Finsupp.support_add hi
  rcases Finset.mem_union.mp hu with hx | hy
  · exact le_max_of_le_left (Finset.le_sup (f := fun i => (Bombieri.weight q m i : WithBot ℕ)) hx)
  · exact le_max_of_le_right (Finset.le_sup (f := fun i => (Bombieri.weight q m i : WithBot ℕ)) hy)

theorem towerWeightedDegree_eq_bot_iff (x : LangTower F q hq m) :
    towerWeightedDegree F q m hq x = ⊥ ↔ x = 0 := by
  classical
  let b := langMonomialBasis F q hq m
  constructor
  · intro h
    apply b.repr.injective
    rw [map_zero]
    apply Finsupp.support_eq_empty.mp
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hle : (Bombieri.weight q m i : WithBot ℕ) ≤ towerWeightedDegree F q m hq x :=
      Finset.le_sup (f := fun i => (Bombieri.weight q m i : WithBot ℕ)) hi
    rw [h] at hle
    simpa using hle
  · rintro rfl
    simp [towerWeightedDegree]

theorem towerWeightedDegree_monomial (i : ℕ × TowerDigit q m) :
    towerWeightedDegree F q m hq (langMonomialBasis F q hq m i) =
      (Bombieri.weight q m i : WithBot ℕ) := by
  classical
  simp [towerWeightedDegree]

#print axioms towerWeightedDegree_add_le
#print axioms towerWeightedDegree_eq_bot_iff
#print axioms towerWeightedDegree_monomial

end BinaryPrimeSums.LangTorsor
