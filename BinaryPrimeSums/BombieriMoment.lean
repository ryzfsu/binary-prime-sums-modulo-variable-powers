/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.BombieriCount
public import BinaryPrimeSums.LangMoment

@[expose] public section

open Polynomial

namespace BinaryPrimeSums

/-- The C7 estimate on the extension-point sum in the Part D convention. -/
theorem xpower_extension_bound_of_fibre_counts
    {K L H : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    [Fintype H] {k : ℕ} (χ : DirichletChar K (X ^ k)) (hχ : χ ≠ 1)
    (labels : H ≃ Additive (Residue K (X ^ k))ˣ)
    (counts : H → ℕ) (W r : ℕ)
    (hcounts : ∑ h, counts h = (Fintype.card K ^ r) ^ 2 - 1)
    (hub : ∀ h, Fintype.card H * counts h ≤ (Fintype.card K ^ r - 1) +
      Fintype.card K ^ r * (Fintype.card K ^ r + 3 * W + 3))
    (hdictionary :
      (∑ y : L, hayesValue K (toHayes K χ) (ArithmeticEuler.normLinear (K := K) y)) =
      ∑ h, χ (labels h) * (counts h : ℂ)) :
    ‖∑ y : L, hayesValue K (toHayes K χ) (ArithmeticEuler.normLinear (K := K) y)‖ ≤
      (Fintype.card H : ℝ) * (3 * (W : ℝ) + 4) * (Fintype.card K : ℝ) ^ r := by
  classical
  letI : Fintype (Additive (Residue K (X ^ k))ˣ) := Fintype.ofEquiv H labels
  have hN : 0 < Fintype.card H := by
    letI : Nonempty H := ⟨labels.symm 0⟩
    exact Fintype.card_pos
  have hS : 1 ≤ Fintype.card K ^ r := by
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
  rw [hdictionary]
  have hsum : ∑ h, χ (labels h) = 0 :=
    (Fintype.sum_equiv labels _ _ (fun _ => rfl)).trans (AddChar.sum_eq_zero_of_ne_one hχ)
  simpa only [Nat.cast_pow] using LangTorsor.Bombieri.moment_bound_of_scaled_counts
    (fun h => χ (labels h)) counts W (Fintype.card K ^ r) hS hN hcounts hub hsum
    (fun h => (χ.norm_apply (labels h)).le)

#print axioms xpower_extension_bound_of_fibre_counts

end BinaryPrimeSums
