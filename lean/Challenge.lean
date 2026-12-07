/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-!
# Main theorem

Let $K$ be a finite field of cardinality $q \ge 3$. Let $n$ and $k$ be natural numbers with $7 \le n$, $k \le n$, and $(4q+10)n^2 \le q^{n-k}$. For every polynomial $A$ over $K$, there exist monic irreducible polynomials $P$ and $Q$ over $K$ of degrees $n-1$ and $n$, respectively, such that $P+Q$ is monic of degree $n$ and $X^k$ divides $P+Q-A$.

Here `monics K n` enumerates the monic polynomials of degree $n$ by their
lower coefficients, and `primes K n` selects the irreducibles from this set.
The case $k=0$ is included, since $X^0=1$.
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

abbrev Poly := Polynomial K

def monics (n : ℕ) : Finset (Poly K) := by
  classical
  exact Finset.univ.image (fun a : Fin n → K => X ^ n + ∑ i : Fin n, monomial i (a i))

def primes (j : ℕ) : Finset (Poly K) := by
  classical
  exact (monics K j).filter Irreducible

end

namespace ResidueClasses

noncomputable section

def PrimeSumsInResidueClasses (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ n k : ℕ, 7 ≤ n → k ≤ n →
    (4 * Fintype.card K + 10) * n^2 ≤ (Fintype.card K)^(n-k) →
    ∀ A : Poly K, ∃ P ∈ primes K (n-1), ∃ Q ∈ primes K n,
      P + Q ∈ monics K n ∧ X^k ∣ (P + Q - A)

/-- Let $K$ be a finite field of cardinality $q \ge 3$. Let $n$ and $k$ be natural numbers with $7 \le n$, $k \le n$, and $(4q+10)n^2 \le q^{n-k}$. For every polynomial $A$ over $K$, there exist monic irreducible polynomials $P$ and $Q$ over $K$ of degrees $n-1$ and $n$, respectively, such that $P+Q$ is monic of degree $n$ and $X^k$ divides $P+Q-A$. -/
theorem _root_.BinaryPrimeSums.prime_sums_mod_X_pow (K : Type*) [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) : PrimeSumsInResidueClasses K := by
  sorry

end
end ResidueClasses
end BinaryPrimeSums
