/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.ClassPairs
public import BinaryPrimeSums.Core.ArithmeticEuler
public import BinaryPrimeSums.Core.Statements

@[expose] public section

open scoped BigOperators
open Polynomial
open BinaryPrimeSums

namespace BinaryPrimeSums.Ternary
noncomputable section

theorem prime_class_isUnit (k j : ℕ) (hj : 2 ≤ j) {P : Poly K}
    (hP : P ∈ primes K j) : IsUnit (classResidue k P) := by
  obtain ⟨_, hdeg, hir⟩ := ArithmeticEuler.mem_primes_iff.mp hP
  have hcoprime : IsCoprime (X : Poly K) P := by
    rcases irreducible_X.isCoprime_or_dvd P with h | ⟨Q, hQ⟩
    · exact h
    · rcases hir.isUnit_or_isUnit hQ with hX | hQunit
      · exact (irreducible_X.not_isUnit hX).elim
      · rw [hQ, natDegree_mul X_ne_zero hQunit.ne_zero, natDegree_X,
          natDegree_eq_zero_of_isUnit hQunit] at hdeg
        omega
  obtain ⟨B, C, hBC⟩ := (hcoprime.symm.pow_right : IsCoprime P ((X : Poly K)^k))
  have hzero : classResidue k ((X : Poly K)^k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hm := congrArg (classResidue k) hBC
  simp only [map_add, map_mul, map_one, hzero, mul_zero, add_zero] at hm
  exact isUnit_iff_exists_inv.mpr ⟨classResidue k B, by simpa only [mul_comm] using hm⟩

private theorem sum_on_prime_classes {S : Type*} [Semiring S] (k j : ℕ) (hj : 2 ≤ j)
    [Fintype (ClassResidue k)ˣ] (f : (ClassResidue k)ˣ → S) :
    (∑ u : (ClassResidue k)ˣ, (residuePrimeCount k j (u : ClassResidue k) : S) * f u) =
      ∑ P ∈ (primes K j).attach, f (prime_class_isUnit k j hj P.property).unit := by
  classical
  simp only [residuePrimeCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  simp_rw [← Finset.sum_attach (primes K j)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P _
  let u := (prime_class_isUnit k j hj P.property).unit
  have hu : (u : ClassResidue k) = classResidue k P := IsUnit.unit_spec _
  have heq (v : (ClassResidue k)ˣ) : classResidue k P.val = (v : ClassResidue k) ↔ v = u := by
    rw [← hu]
    exact ⟨fun h => Units.ext h.symm, fun h => by rw [h]⟩
  change (∑ v : (ClassResidue k)ˣ,
    if classResidue k P.val = (v : ClassResidue k) then f v else 0) = f u
  simp [heq]

theorem class_prime_transform (k j : ℕ) (hj : 2 ≤ j)
    [Fintype (ClassResidue k)ˣ] (χ : DirichletChar K ((X : Poly K)^k)) :
    (∑ u : Additive (ClassResidue k)ˣ,
      ((j : ℂ) * (residuePrimeCount k j (u.toMul : ClassResidue k) : ℂ)) * χ u) =
      ∑ P ∈ primes K j, (j : ℂ) * hayesValue K (toHayes K χ) P := by
  classical
  rw [← (Additive.ofMul : (ClassResidue k)ˣ ≃ Additive (ClassResidue k)ˣ).sum_comp]
  change (∑ u : (ClassResidue k)ˣ, ((j : ℂ) *
    (residuePrimeCount k j (u : ClassResidue k) : ℂ)) * χ (Additive.ofMul u)) = _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, sum_on_prime_classes k j hj, Finset.mul_sum]
  rw [← Finset.sum_attach (primes K j)]
  apply Finset.sum_congr rfl
  intro P _
  congr 1
  unfold hayesValue
  dsimp only
  rw [dite_eq_left (show IsUnit (Ideal.Quotient.mk (Ideal.span {(X : Poly K)^k}) P.val) from prime_class_isUnit k j hj P.property)]
  rfl

theorem class_prime_mass (k j : ℕ) (hj : 2 ≤ j) [Fintype (ClassResidue k)ˣ] :
    (∑ u : Additive (ClassResidue k)ˣ,
      (j : ℝ) * (residuePrimeCount k j (u.toMul : ClassResidue k) : ℝ)) =
      (j : ℝ) * ((primes K j).card : ℝ) := by
  classical
  rw [← (Additive.ofMul : (ClassResidue k)ˣ ≃ Additive (ClassResidue k)ˣ).sum_comp]
  change (∑ u : (ClassResidue k)ˣ,
    (j : ℝ) * (residuePrimeCount k j (u : ClassResidue k) : ℝ)) = _
  rw [← Finset.mul_sum]
  have hm := sum_on_prime_classes k j hj (fun _ => (1 : ℝ))
  simp [nsmul_eq_mul] at hm
  rw [hm]

#print axioms prime_class_isUnit
#print axioms class_prime_transform
#print axioms class_prime_mass

end
end BinaryPrimeSums.Ternary
