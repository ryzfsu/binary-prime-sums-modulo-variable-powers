/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.XPowerFactor
public import BinaryPrimeSums.LangMoment
public import BinaryPrimeSums.EvenTransfer

@[expose] public section

open Polynomial

namespace BinaryPrimeSums

variable {K : Type*} [Field K] [Fintype K]

/-- An extension-point bound in every sufficiently large even degree supplies
the frozen root-radius premise. The witness extension may depend on the degree. -/
theorem weilDirichletFqXPower_of_even_extension_bounds
    (hcount : ∀ (k : ℕ), 2 ≤ k → ∀ (χ : DirichletChar K (X ^ k)), χ ≠ 1 →
      ∃ (C : ℝ) (N : ℕ), ∀ (r : ℕ), N ≤ r → 0 < r →
        ∃ (L : Type*) (_ : Field L) (_ : Fintype L) (_ : Algebra K L),
          Module.finrank K L = 2 * r ∧
          ‖∑ y : L, hayesValue K (toHayes K χ) (ArithmeticEuler.normLinear (K := K) y)‖ ≤
            C * (Fintype.card K : ℝ) ^ r) : WeilDirichletFqXPower K := by
  apply weilDirichletFqXPower_of_even_moments
  · intro k χ hχ
    by_cases hk : 0 < k
    · exact xpower_inverse_roots hk χ hχ
    · have hk0 : k = 0 := by omega
      subst k
      exact (hχ (xpower_zero_char_eq_one χ)).elim
  · intro k χ hχ
    by_cases hk : 2 ≤ k
    · obtain ⟨C, N, h⟩ := hcount k hk χ hχ
      refine ⟨C, N, ?_⟩
      intro r hr hrpos
      obtain ⟨L, hField, hFinite, hAlg, hdeg, hb⟩ := h r hr hrpos
      letI := hField
      letI := hFinite
      letI := hAlg
      obtain ⟨roots, _, hcoeff⟩ := xpower_inverse_roots (by omega : 0 < k) χ hχ
      have he := dirichlet_root_moment_eq_neg_sum_normLinear (L := L) χ roots hcoeff
      rw [hdeg] at he
      rw [hayes_log_derivative (toHayes K χ) roots hcoeff _ (by omega), he, neg_neg]
      exact hb
    · have hkle : k = 0 ∨ k = 1 := by omega
      rcases hkle with rfl | rfl
      · exact (hχ (xpower_zero_char_eq_one χ)).elim
      · refine ⟨0, 1, ?_⟩
        intro r _ hrpos
        rw [hayes_log_derivative (toHayes K χ) [] (xpower_one_inverse_roots χ hχ) _
          (by omega)]
        simp

#print axioms weilDirichletFqXPower_of_even_extension_bounds

end BinaryPrimeSums
