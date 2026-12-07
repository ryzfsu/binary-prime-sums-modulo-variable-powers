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

/-- A coefficient below the truncation can be recovered from a divisibility witness. -/
theorem coeff_eq_of_X_pow_dvd_sub {E : Type*} [CommRing E]
    {A B : E[X]} {k n : ℕ} (hn : n < k) (h : X ^ k ∣ A - B) :
    A.coeff n = B.coeff n := by
  obtain ⟨C, hC⟩ := h
  have hzero : (X ^ k * C).coeff n = 0 := by
    rw [mul_comm, coeff_mul_X_pow']
    simp [Nat.not_le_of_gt hn]
  exact sub_eq_zero.mp (by rw [← coeff_sub, hC, hzero])

/-- The coefficient at index n of a product gives the triangular convolution. -/
theorem coeff_mul_eq_triangular {E : Type*} [CommRing E] (A B : E[X]) (n : ℕ) :
    (A * B).coeff n = ∑ t ∈ Finset.range (n + 1), A.coeff t * B.coeff (n - t) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A.coeff i * B.coeff j) n

#print axioms coeff_eq_of_X_pow_dvd_sub
#print axioms coeff_mul_eq_triangular

end BinaryPrimeSums.LangTorsor
