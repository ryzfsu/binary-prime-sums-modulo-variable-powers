/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.DischargeOfFibreCounts
public import BinaryPrimeSums.TowerFibreMoment
public import BinaryPrimeSums.LabelDictAndPartition

/-!
# The unconditional residue class theorem

Combines the passage from fibre counts to prime sums, the uniform upper
bound for twisted fibres of the Lang tower, and the dictionary between
geometric fibres and residue labels.
-/

@[expose] public section

open Polynomial
open scoped BigOperators
open BinaryPrimeSums.LangTorsor

namespace BinaryPrimeSums.ResidueClasses

noncomputable section
open Classical

private theorem le_three_pow (n : ℕ) : n ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
    omega

theorem _root_.BinaryPrimeSums.prime_sums_mod_X_pow (K : Type*) [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) : PrimeSumsInResidueClasses K := by
  obtain ⟨p, f, hp_prime, hcp, hf, hcardK⟩ := finiteField_char_data K
  haveI : Fact p.Prime := ⟨hp_prime⟩
  haveI : CharP K p := hcp
  haveI : CharP (AlgebraicClosure K) p := charP_algebraicClosure K p
  have hqK : p ^ f = Fintype.card K := hcardK.symm
  have hq2 : 2 ≤ p ^ f := by omega
  apply BinaryPrimeSums.prime_sums_mod_X_pow_of_fibre_counts K hq
  intro k hk χ _hχ
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  let W : ℕ :=
    (Finset.univ : Finset (TowerDigit (p ^ f) m)).sup (fun i => langBasisWeight (p ^ f) m i.1 i.2)
  have hW : ∀ i : TowerDigit (p ^ f) m, langBasisWeight (p ^ f) m i.1 i.2 ≤ W :=
    fun i => Finset.le_sup (f := fun j : TowerDigit (p ^ f) m =>
      langBasisWeight (p ^ f) m j.1 j.2) (Finset.mem_univ i)
  refine ⟨W, 2 * W + 5, ?_⟩
  intro r hr hrpos
  let L := fixedSubfield K (2 * r) (by omega)
  letI : Fintype L := fixedSubfieldFintype K (2 * r) (by omega)
  let H := (Residue K ((X : K[X]) ^ (m + 1)))ˣ
  letI : Fintype H := residueUnitsFintype K m
  let labels : H ≃ Additive (Residue K ((X : K[X]) ^ (m + 1)))ˣ := Additive.ofMul
  let counts : H → ℕ := fun h => (geomFibre K m r hrpos h).card
  refine ⟨L, H, inferInstance, inferInstance, inferInstance, inferInstance, labels, counts,
    fixedSubfield_finrank K (2 * r) (by omega),
    geomFibre_sum_card K m r hrpos, ?_,
    geomFibre_dictionary K m r hrpos χ⟩
  intro h
  have hS : 2 * W + 5 ≤ Fintype.card K ^ r := by
    calc
      2 * W + 5 ≤ r := hr
      _ ≤ 3 ^ r := le_three_pow r
      _ ≤ Fintype.card K ^ r := Nat.pow_le_pow_left hq r
  rw [residueUnits_card_eq_langRank K (p ^ f) m hqK]
  exact tower_fibre_upper (K := K) (E := AlgebraicClosure K)
    p f m W (Fintype.card K ^ r) hf hq2 hS hW
    (towerWeightedDegree_one K (p ^ f) hq2 m)
    (towerWeightedDegree_norm_natDegree_le K (p ^ f) hq2 m)
    (geomFibre K m r hrpos h) (geomFibre_ne_zero K m r hrpos h)
    (labelC0 K m h) (labelC0_pow K (p ^ f) m hqK h)
    (labelA K m h) (labelA_zero K m h) (labelA_fix K (p ^ f) m hqK h)
    (iterFrob K (AlgebraicClosure K) r) (iterFrob_apply K (AlgebraicClosure K) r)
    (iterFrob_algebraMap K (AlgebraicClosure K) r)
    (fun u hu P hP => geomFibre_twist_eval K p f m r hf hq2 hqK hrpos h u hu P hP)

end
end BinaryPrimeSums.ResidueClasses

#print axioms BinaryPrimeSums.prime_sums_mod_X_pow
