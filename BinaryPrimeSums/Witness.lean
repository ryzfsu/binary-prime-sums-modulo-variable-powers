/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.Consumers
public import BinaryPrimeSums.PolynomialJacobi

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.Ternary

/-- Explicit witnesses for the two adjacent degrees in a fixed residue class. -/
def ClassWitness (n k : ℕ) (A : Poly K) : Prop :=
  ∃ F P Q : Poly K, F.Monic ∧ F.natDegree = n ∧ InClass K k A F ∧
    P.Monic ∧ Irreducible P ∧ P.natDegree = n - 1 ∧
    Q.Monic ∧ Irreducible Q ∧ Q.natDegree = n ∧ F = P + Q

/-- A positive representation count yields explicit monic irreducibles. -/
theorem exists_of_positive_repr {n k : ℕ} {A F : Poly K}
    (hn : 0 < n) (hF : F ∈ monics K n) (hA : InClass K k A F)
    (hR : 0 < reprCount K n F) : ClassWitness n k A := by
  classical
  obtain ⟨hFm, hFd⟩ := (mem_monics_iff K n F).mp hF
  unfold reprCount at hR
  obtain ⟨P, hP⟩ := Finset.card_pos.mp hR
  obtain ⟨hP, hQi⟩ := Finset.mem_filter.mp hP
  unfold primes at hP
  obtain ⟨hP, hPi⟩ := Finset.mem_filter.mp hP
  obtain ⟨hPm, hPd⟩ := (mem_monics_iff K (n - 1) P).mp hP
  have hlt : P.natDegree < n := by rw [hPd]; omega
  obtain ⟨hQm, hQd⟩ := (mem_monics_iff K n (F - P)).mp (reflected_monic K F P hFm hFd hlt)
  exact ⟨F, P, F - P, hFm, hFd, hA, hPm, hPi, hPd, hQm, hQi, hQd, by ring⟩

end BinaryPrimeSums.Ternary

#print axioms BinaryPrimeSums.Ternary.exists_of_positive_repr
