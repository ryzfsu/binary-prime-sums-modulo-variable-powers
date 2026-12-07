/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.Core.Statements
public import BinaryPrimeSums.Consumers
public import BinaryPrimeSums.PolynomialJacobi

@[expose] public section

open scoped BigOperators
open Polynomial
open BinaryPrimeSums

namespace BinaryPrimeSums.Ternary
noncomputable section

abbrev ClassResidue (k : ℕ) := Residue K ((X : Poly K)^k)

def classResidue (k : ℕ) : Poly K →+* ClassResidue k := Ideal.Quotient.mk _

theorem inClass_iff_residue (k : ℕ) (A F : Poly K) :
    InClass K k A F ↔ classResidue k F = classResidue k A := by
  rw [← sub_eq_zero, ← map_sub]
  change _ ↔ Ideal.Quotient.mk _ (F - A) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton.symm

def residuePrimeCount (k j : ℕ) (x : ClassResidue k) : ℕ := by
  classical
  exact ((primes K j).filter (fun P => classResidue k P = x)).card

def classPairs (n k : ℕ) (A : Poly K) : Finset (Poly K × Poly K) := by
  classical
  exact ((primes K (n-1) ×ˢ primes K n).filter (fun pq => InClass K k A (pq.1 + pq.2)))

def classPairCount (n k : ℕ) (A : Poly K) : ℕ := (classPairs n k A).card

theorem class_convolution (n k : ℕ) (A : Poly K) [Fintype (ClassResidue k)] :
    (∑ x : ClassResidue k, residuePrimeCount k (n-1) x *
      residuePrimeCount k n (classResidue k A - x)) = classPairCount n k A := by
  classical
  unfold residuePrimeCount classPairCount classPairs
  simp only [Finset.card_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro P hP
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (classResidue k P)]
  · simp only [ite_eq_left rfl]
    apply Finset.sum_congr rfl
    intro Q hQ
    rw [inClass_iff_residue, map_add]
    rw [eq_sub_iff_add_eq, add_comm (classResidue k Q)]
  · intro x hx hne
    simp [Ne.symm hne]
  · simp

theorem classPairCount_pos_of_residue {n k : ℕ} {A : Poly K} {x : ClassResidue k}
    (hP : 0 < residuePrimeCount k (n-1) x)
    (hQ : 0 < residuePrimeCount k n (classResidue k A - x)) :
    0 < classPairCount n k A := by
  classical
  unfold residuePrimeCount at hP hQ
  obtain ⟨P, hP⟩ := Finset.card_pos.mp hP
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hQ
  obtain ⟨hP, hp⟩ := Finset.mem_filter.mp hP
  obtain ⟨hQ, hq⟩ := Finset.mem_filter.mp hQ
  unfold classPairCount classPairs
  apply Finset.card_pos.mpr
  refine ⟨(P,Q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP,hQ⟩, ?_⟩⟩
  rw [inClass_iff_residue, map_add, hp, hq]
  abel

theorem classPairCount_zero (n : ℕ) (A : Poly K) :
    classPairCount n 0 A = (primes K (n-1)).card * (primes K n).card := by
  classical
  simp [classPairCount, classPairs, InClass]

theorem classPairCount_pos_zero {n : ℕ} {A : Poly K}
    (hP : 0 < (primes K (n-1)).card) (hQ : 0 < (primes K n).card) :
    0 < classPairCount n 0 A := by
  rw [classPairCount_zero]
  exact Nat.mul_pos hP hQ

theorem exists_of_classPairCount {n k : ℕ} {A : Poly K}
    (hn : 2 ≤ n) (h : 0 < classPairCount n k A) :
    ∃ F ∈ monics K n, InClass K k A F ∧ 0 < reprCount K n F := by
  classical
  unfold classPairCount classPairs at h
  obtain ⟨⟨P,Q⟩, hpq⟩ := Finset.card_pos.mp h
  obtain ⟨hpq, hc⟩ := Finset.mem_filter.mp hpq
  obtain ⟨hP,hQ⟩ := Finset.mem_product.mp hpq
  have hdP := ((mem_monics_iff K _ P).mp (Finset.mem_filter.mp hP).1).2
  obtain ⟨hmQ, hdQ⟩ := (mem_monics_iff K _ Q).mp (Finset.mem_filter.mp hQ).1
  have hd : P.natDegree < Q.natDegree := by omega
  have hF := reflected_monic K Q (-P) hmQ hdQ (by simpa [hdQ] using hd)
  refine ⟨P+Q, ?_, hc, ?_⟩
  · simpa [add_comm] using hF
  · apply Finset.card_pos.mpr
    exact ⟨P, Finset.mem_filter.mpr ⟨hP, by
      simpa using (Finset.mem_filter.mp hQ).2⟩⟩

theorem explicit_exists_of_classPairCount {n k : ℕ} {A : Poly K}
    (hn : 2 ≤ n) (h : 0 < classPairCount n k A) :
    ∃ F P Q : Poly K, F.Monic ∧ F.natDegree = n ∧ InClass K k A F ∧
      P.Monic ∧ P.natDegree = n-1 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = n ∧ Irreducible Q ∧ F = P + Q := by
  classical
  obtain ⟨F,hF,hc,hrep⟩ := exists_of_classPairCount hn h
  obtain ⟨hmF,hdF⟩ := (mem_monics_iff K _ F).mp hF
  unfold reprCount at hrep
  obtain ⟨P,hP⟩ := Finset.card_pos.mp hrep
  obtain ⟨hP,hiQ⟩ := Finset.mem_filter.mp hP
  obtain ⟨hP,hiP⟩ := Finset.mem_filter.mp hP
  obtain ⟨hmP,hdP⟩ := (mem_monics_iff K _ P).mp hP
  obtain ⟨hmQ,hdQ⟩ := (mem_monics_iff K _ (F-P)).mp
    (reflected_monic K F P hmF hdF (by omega))
  exact ⟨F,P,F-P,hmF,hdF,hc,hmP,hdP,hiP,hmQ,hdQ,hiQ,by abel⟩

end
end BinaryPrimeSums.Ternary

#print axioms BinaryPrimeSums.Ternary.class_convolution
#print axioms BinaryPrimeSums.Ternary.classPairCount_pos_zero
#print axioms BinaryPrimeSums.Ternary.exists_of_classPairCount
#print axioms BinaryPrimeSums.Ternary.explicit_exists_of_classPairCount
#print axioms BinaryPrimeSums.Ternary.classPairCount_pos_of_residue
