/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

noncomputable section
open Classical

theorem finiteField_char_data (K : Type*) [Field K] [Fintype K] :
    ∃ (p f : ℕ), p.Prime ∧ CharP K p ∧ 1 ≤ f ∧ Fintype.card K = p ^ f := by
  let p := ringChar K
  haveI : CharP K p := ringChar.charP K
  obtain ⟨n, hp, hcard⟩ := FiniteField.card K p
  exact ⟨p, n.val, hp, inferInstance, n.pos, hcard⟩

theorem charP_algebraicClosure (K : Type*) [Field K] (p : ℕ) [CharP K p] :
    CharP (AlgebraicClosure K) p :=
  ⟨fun n => by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K)),
      map_eq_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective,
      CharP.cast_eq_zero_iff K p]⟩

/-- The `n`-th iterate of the `|K|`-power Frobenius ring endomorphism on a `K`-algebra `E`. -/
def iterFrob (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] (n : ℕ) : E →+* E :=
  (FiniteField.frobeniusAlgHom K E).toRingHom ^ n

theorem iterFrob_apply (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E]
    (n : ℕ) (x : E) :
    iterFrob K E n x = x ^ (Fintype.card K ^ n) := by
  let φ := FiniteField.frobeniusAlgHom K E
  change (φ.toRingHom ^ n) x = x ^ (Fintype.card K ^ n)
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change (φ.toRingHom ^ n) (φ x) = _
    rw [ih]
    change (x ^ Fintype.card K) ^ (Fintype.card K ^ n) = _
    rw [← pow_mul, pow_succ']

theorem iterFrob_algebraMap (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E]
    (n : ℕ) (c : K) :
    iterFrob K E n (algebraMap K E c) = algebraMap K E c := by
  let φ := FiniteField.frobeniusAlgHom K E
  change (φ.toRingHom ^ n) (algebraMap K E c) = algebraMap K E c
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    change (φ.toRingHom ^ n) (φ (algebraMap K E c)) = algebraMap K E c
    exact (congrArg (φ.toRingHom ^ n) (φ.commutes c)).trans ih

/-- The fixed subfield of the `d`-th Frobenius iterate inside `AlgebraicClosure K`. -/
def fixedSubfield (K : Type*) [Field K] [Fintype K] (d : ℕ) (_hd : 0 < d) :
    IntermediateField K (AlgebraicClosure K) where
  carrier := {x : AlgebraicClosure K | iterFrob K (AlgebraicClosure K) d x = x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, ha, hb]
  one_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact map_one _
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact map_zero _
  algebraMap_mem' c := iterFrob_algebraMap K (AlgebraicClosure K) d c
  inv_mem' x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [map_inv₀, hx]

def fixedPoly (K : Type*) [Field K] [Fintype K] (d : ℕ) : (AlgebraicClosure K)[X] :=
  X ^ (Fintype.card K ^ d) - X

private theorem fixedPoly_monic (K : Type*) [Field K] [Fintype K] (d : ℕ) (hd : 0 < d) :
    (fixedPoly K d).Monic := by
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hQ2 : 2 ≤ Fintype.card K ^ d := by
    calc
      2 ≤ Fintype.card K ^ 1 := by simp [hq2]
      _ ≤ Fintype.card K ^ d := Nat.pow_le_pow_right (by omega) hd
  exact monic_X_pow_sub ((natDegree_lt_iff_degree_lt X_ne_zero).mp (by rw [natDegree_X]; omega))

private theorem fixedPoly_natDegree (K : Type*) [Field K] [Fintype K] (d : ℕ) (hd : 0 < d) :
    (fixedPoly K d).natDegree = Fintype.card K ^ d := by
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hQ2 : 2 ≤ Fintype.card K ^ d := by
    calc
      2 ≤ Fintype.card K ^ 1 := by simp [hq2]
      _ ≤ Fintype.card K ^ d := Nat.pow_le_pow_right (by omega) hd
  unfold fixedPoly
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; omega),
    natDegree_X_pow]

private theorem fixedPoly_separable (K : Type*) [Field K] [Fintype K] (d : ℕ) (hd : 0 < d) :
    (fixedPoly K d).Separable := by
  obtain ⟨p, f, hp_prime, hcp, hf, hcardK⟩ := finiteField_char_data K
  haveI : Fact p.Prime := ⟨hp_prime⟩
  haveI : CharP K p := hcp
  haveI : CharP (AlgebraicClosure K) p := charP_algebraicClosure K p
  have hQp : p ∣ Fintype.card K ^ d := by
    rw [hcardK, ← pow_mul]
    exact dvd_pow_self p (Nat.mul_ne_zero (by omega) (by omega))
  have hQ0 : ((Fintype.card K ^ d : ℕ) : AlgebraicClosure K) = 0 :=
    (CharP.cast_eq_zero_iff (AlgebraicClosure K) p (Fintype.card K ^ d)).mpr hQp
  have hderiv : Polynomial.derivative (fixedPoly K d) = -1 := by
    unfold fixedPoly
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      hQ0, map_zero, zero_mul, zero_sub]
  rw [Polynomial.Separable, hderiv]
  exact ⟨0, -1, by ring⟩

theorem mem_fixedSubfield_iff_mem_roots (K : Type*) [Field K] [Fintype K]
    (d : ℕ) (hd : 0 < d) (x : AlgebraicClosure K) :
    x ∈ fixedSubfield K d hd ↔ x ∈ (fixedPoly K d).roots.toFinset := by
  have hne : fixedPoly K d ≠ 0 := (fixedPoly_monic K d hd).ne_zero
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
  simp only [fixedPoly, eval_sub, eval_pow, eval_X, sub_eq_zero]
  change iterFrob K (AlgebraicClosure K) d x = x ↔ x ^ (Fintype.card K ^ d) = x
  rw [iterFrob_apply]

def fixedSubfieldEquivRoots (K : Type*) [Field K] [Fintype K]
    (d : ℕ) (hd : 0 < d) :
    fixedSubfield K d hd ≃ ↥((fixedPoly K d).roots.toFinset) where
  toFun x := ⟨x.val, (mem_fixedSubfield_iff_mem_roots K d hd x.val).mp x.property⟩
  invFun x := ⟨x.val, (mem_fixedSubfield_iff_mem_roots K d hd x.val).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def fixedSubfieldFintype (K : Type*) [Field K] [Fintype K] (d : ℕ) (hd : 0 < d) :
    Fintype (fixedSubfield K d hd) :=
  Fintype.ofEquiv _ (fixedSubfieldEquivRoots K d hd).symm

theorem fixedSubfield_card (K : Type*) [Field K] [Fintype K] (d : ℕ) (hd : 0 < d)
    [Fintype (fixedSubfield K d hd)] :
    Fintype.card (fixedSubfield K d hd) = Fintype.card K ^ d := by
  have hsplit : (fixedPoly K d).Splits := IsAlgClosed.splits (fixedPoly K d)
  have hcard : (fixedPoly K d).roots.card = (fixedPoly K d).natDegree :=
    hsplit.natDegree_eq_card_roots.symm
  have hnodup : (fixedPoly K d).roots.Nodup :=
    Polynomial.nodup_roots (fixedPoly_separable K d hd)
  rw [Fintype.card_congr (fixedSubfieldEquivRoots K d hd), Fintype.card_coe,
    Multiset.toFinset_card_of_nodup hnodup, hcard, fixedPoly_natDegree K d hd]

private theorem card_eq_pow_finrank (K V : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] :
    Fintype.card V = Fintype.card K ^ Module.finrank K V := by
  haveI : Module.Finite K V :=
    ⟨⟨Finset.univ, eq_top_iff.mpr fun x _ => Submodule.subset_span (by simp)⟩⟩
  let b := Module.Free.chooseBasis K V
  letI : Fintype (Module.Free.ChooseBasisIndex K V) := Fintype.ofFinite _
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Module.finrank_eq_card_basis b]

theorem fixedSubfield_finrank (K : Type*) [Field K] [Fintype K] (d : ℕ) (hd : 0 < d) :
    Module.finrank K (fixedSubfield K d hd) = d := by
  letI : Fintype (fixedSubfield K d hd) := fixedSubfieldFintype K d hd
  have h1 := card_eq_pow_finrank K (fixedSubfield K d hd)
  have h2 := fixedSubfield_card K d hd
  have heq : Fintype.card K ^ Module.finrank K (fixedSubfield K d hd) = Fintype.card K ^ d :=
    h1.symm.trans h2
  have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
  rcases lt_trichotomy (Module.finrank K (fixedSubfield K d hd)) d with hlt | he | hgt
  · exact absurd heq (ne_of_lt (Nat.pow_lt_pow_right hq1 hlt))
  · exact he
  · exact absurd heq.symm (ne_of_lt (Nat.pow_lt_pow_right hq1 hgt))

#print axioms finiteField_char_data
#print axioms charP_algebraicClosure
#print axioms iterFrob_apply
#print axioms iterFrob_algebraMap
#print axioms fixedSubfield_card
#print axioms fixedSubfield_finrank

end
end BinaryPrimeSums.LangTorsor
