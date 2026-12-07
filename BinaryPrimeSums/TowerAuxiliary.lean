/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangTowerDegree
public import BinaryPrimeSums.BombieriAuxiliary
public import BinaryPrimeSums.BombieriCount

@[expose] public section

namespace BinaryPrimeSums.LangTorsor

open scoped BigOperators

variable (K : Type*) [Field K] (q m : ℕ) (hq : 2 ≤ q)

theorem sum_monomials_of_towerWeightedDegree_le (x : LangTower K q hq m) (D : ℕ)
    (hx : towerWeightedDegree K q m hq x ≤ (D : WithBot ℕ)) :
    x = ∑ t ∈ Bombieri.weightIndices q m D,
      (langMonomialBasis K q hq m).repr x t • langMonomialBasis K q hq m t := by
  classical
  let b := langMonomialBasis K q hq m
  conv_lhs =>
    rw [← b.repr.symm_apply_apply x, Module.Basis.repr_symm_apply]
  change (∑ i ∈ (b.repr x).support, b.repr x i • b i) = _
  apply Finset.sum_subset
  · intro i hi
    have hw : (Bombieri.weight q m i : WithBot ℕ) ≤ (D : WithBot ℕ) :=
      (Finset.le_sup (f := fun i => (Bombieri.weight q m i : WithBot ℕ)) hi).trans hx
    have hw' : Bombieri.weight q m i ≤ D := WithBot.coe_le_coe.mp hw
    have hN : 0 < langRank q m := by
      unfold langRank
      exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
    have hi' : i.1 ≤ D := by
      unfold Bombieri.weight at hw'
      calc
        i.1 = 1 * i.1 := (one_mul _).symm
        _ ≤ langRank q m * i.1 := Nat.mul_le_mul_right _ hN
        _ ≤ D := by omega
    simp [Bombieri.weightIndices, hi', hw']
  · intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]

theorem tower_bombieri_auxiliary
    (hmul : ∀ x y : LangTower K q hq m,
      towerWeightedDegree K q m hq (x * y) =
        towerWeightedDegree K q m hq x + towerWeightedDegree K q m hq y)
    (hone : towerWeightedDegree K q m hq 1 = 0)
    (W S : ℕ) (hS : 2 * W + 5 ≤ S)
    (hW : ∀ i : TowerDigit q m, langBasisWeight q m i.1 i.2 ≤ W)
    (twist : LangTower K q hq m →ₗ[K] LangTower K q hq m)
    (htwist : ∀ i, towerWeightedDegree K q m hq (twist (langMonomialBasis K q hq m i)) ≤
      (Bombieri.weight q m i : WithBot ℕ)) :
    let A := S - 1
    let B := S + 3 * W + 3
    let I := Bombieri.weightIndices q m A
    let J := Bombieri.weightIndices q m B
    let b := langMonomialBasis K q hq m
    ∃ c : ((ℕ × TowerDigit q m) × (ℕ × TowerDigit q m)) → K,
      (∑ p ∈ I ×ˢ J, c p • ((b p.1) ^ S * twist (b p.2))) = 0 ∧
      (∑ p ∈ I ×ˢ J, c p • (b p.1 * (b p.2) ^ S)) ≠ 0 ∧
      towerWeightedDegree K q m hq (∑ p ∈ I ×ˢ J, c p • (b p.1 * (b p.2) ^ S)) ≤
        ((A + S * B : ℕ) : WithBot ℕ) := by
  classical
  let v : BombieriAuxiliary.WeightedValuation (LangTower K q hq m) :=
    ⟨towerWeightedDegree K q m hq, (towerWeightedDegree_eq_bot_iff K q m hq 0).2 rfl,
      towerWeightedDegree_eq_bot_iff K q m hq, hone, towerWeightedDegree_add_le K q m hq, hmul⟩
  let A := S - 1
  let B := S + 3 * W + 3
  let indices := Bombieri.weightIndices q m
  let b := langMonomialBasis K q hq m
  have hcard := Bombieri.count_budget W S hS (fun D => (indices D).card)
    (fun D => Bombieri.weightIndices_bounds q m hq W D hW)
  have hmem : ∀ D i, i ∈ indices D → Bombieri.weight q m i ≤ D :=
    fun D i hi => (Finset.mem_filter.mp hi).2
  refine BombieriAuxiliary.bombieri_C2_C3_abstract v A B S (by dsimp [A]; omega)
    (indices A) (indices B) (indices (S * A + B)) hcard b (Bombieri.weight q m)
    (towerWeightedDegree_monomial K q m hq) (hmem A) (hmem B)
    (Bombieri.weight_injective q m hq) twist ?_
  intro i hi j hj
  refine ⟨b.repr ((b i) ^ S * twist (b j)), ?_⟩
  apply sum_monomials_of_towerWeightedDegree_le
  change v.val ((b i) ^ S * twist (b j)) ≤ ↑(S * A + B)
  rw [v.val_mul, v.val_pow_coe (towerWeightedDegree_monomial K q m hq i)]
  have hleft : S * Bombieri.weight q m i ≤ S * A := Nat.mul_le_mul_left _ (hmem A i hi)
  have hright : v.val (twist (b j)) ≤ (B : WithBot ℕ) :=
    (htwist j).trans (WithBot.coe_le_coe.mpr (hmem B j hj))
  change _ ≤ WithBot.some (S * A + B)
  rw [WithBot.coe_add]
  exact add_le_add (WithBot.coe_le_coe.mpr hleft) hright

#print axioms sum_monomials_of_towerWeightedDegree_le
#print axioms tower_bombieri_auxiliary

end BinaryPrimeSums.LangTorsor
