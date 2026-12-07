/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.RootBoundsFromExtensionCounts
public import BinaryPrimeSums.BombieriMoment

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.ResidueClasses

theorem _root_.BinaryPrimeSums.prime_sums_mod_X_pow_of_fibre_counts
    (K : Type*) [Field K] [Fintype K] (hq : 3 ≤ Fintype.card K)
    (hfibres : ∀ (k : ℕ), 2 ≤ k → ∀ (χ : DirichletChar K (X ^ k)), χ ≠ 1 →
      ∃ (W N : ℕ), ∀ (r : ℕ), N ≤ r → 0 < r →
        ∃ (L H : Type*) (_ : Field L) (_ : Fintype L) (_ : Algebra K L)
          (_ : Fintype H) (labels : H ≃ Additive (Residue K (X ^ k))ˣ) (counts : H → ℕ),
          Module.finrank K L = 2 * r ∧
          (∑ h, counts h = (Fintype.card K ^ r) ^ 2 - 1) ∧
          (∀ h, Fintype.card H * counts h ≤ (Fintype.card K ^ r - 1) +
            Fintype.card K ^ r * (Fintype.card K ^ r + 3 * W + 3)) ∧
          ((∑ y : L, hayesValue K (toHayes K χ) (ArithmeticEuler.normLinear (K := K) y)) =
            ∑ h, χ (labels h) * (counts h : ℂ))) : PrimeSumsInResidueClasses K := by
  apply BinaryPrimeSums.prime_sums_mod_X_pow_of_root_bound hq
  apply weilDirichletFqXPower_of_even_extension_bounds
  intro k hk χ hχ
  obtain ⟨W, N, hW⟩ := hfibres k hk χ hχ
  refine ⟨(Nat.card (Additive (Residue K (X ^ k))ˣ) : ℝ) * (3 * (W : ℝ) + 4), N, ?_⟩
  intro r hr hrpos
  obtain ⟨L, H, hField, hFinite, hAlg, hH, labels, counts, hdeg, htotal, hupper, hdict⟩ :=
    hW r hr hrpos
  letI := hField
  letI := hFinite
  letI := hAlg
  letI := hH
  refine ⟨L, hField, hFinite, hAlg, hdeg, ?_⟩
  have hcard : Nat.card (Additive (Residue K (X ^ k))ˣ) = Fintype.card H :=
    (Nat.card_congr labels.symm).trans Nat.card_eq_fintype_card
  rw [hcard]
  exact xpower_extension_bound_of_fibre_counts χ hχ labels counts W r htotal hupper hdict

#print axioms BinaryPrimeSums.prime_sums_mod_X_pow_of_fibre_counts

end BinaryPrimeSums.ResidueClasses
