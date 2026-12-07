/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.ResidueWidth
public import BinaryPrimeSums.Core.CrtSplit

@[expose] public section

open Polynomial
namespace BinaryPrimeSums.ResidueClasses
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The number of locally admissible ordered residue pairs, computed from the prime powers. -/
def splitProduct (M A : Poly K) : ℕ :=
  ∏ i : factorIndices M, (Fintype.card K ^
    ((factorPoly M i).natDegree * (factorExp M i - 1)) *
    (Fintype.card K ^ (factorPoly M i).natDegree -
      (if AdjoinRoot.mk (factorPoly M i) A = 0 then 1 else 2)))

theorem admissible_card_eq_splitProduct (M A : Poly K) [Fintype (UnitClass M)] (hM : M ≠ 0) :
    (admissible M A).card = splitProduct M A :=
  (admissible_card_eq_natCard M A).trans (polynomial_crt_unit_split_count_explicit M A hM)

/-- An explicit finite-modulus threshold in terms of the prime-power factorization. -/
theorem polynomial_sum_in_residue_of_crt (M : Poly K) (hM : M.Monic)
    (weil : WeilDirichletFqT K) (A : Poly K) {m n : ℕ}
    (hmn : m < n) (hd : M.natDegree < m)
    (budget :
      4 * (Nat.card (Residue K M)ˣ : ℝ)^2 * ((M.natDegree : ℝ) + 2)^2 /
        (Fintype.card K : ℝ)^m +
      4 * (Nat.card (Residue K M)ˣ : ℝ)^2 * ((M.natDegree : ℝ) + 2)^2 /
        (Fintype.card K : ℝ)^n < (splitProduct M A : ℝ)) :
    ∃ P ∈ primes K m, ∃ Q ∈ primes K n,
      P + Q ∈ monics K n ∧ M ∣ (P + Q - A) := by
  letI := unitClassFintype M hM.ne_zero
  have he : Nat.card (Residue K M)ˣ = Fintype.card (UnitClass M) :=
    Nat.card_eq_fintype_card (α := UnitClass M)
  apply polynomial_sum_in_residue M hM weil A (by omega) hmn hd
  rw [admissible_card_eq_splitProduct M A hM.ne_zero]
  simpa only [groupSize, he] using budget

/-- The one-coefficient criterion with the same explicit local budget. -/
theorem polynomial_sum_in_residue_with_nextCoeff_of_crt (M : Poly K) (hM : M.Monic)
    (weil : WeilDirichletFqT K) (A : Poly K) (b : K) {m n : ℕ}
    (hmn : m < n) (hd : M.natDegree < m)
    (budget :
      4 * (Nat.card (Residue K M)ˣ : ℝ)^2 * ((M.natDegree : ℝ) + 2)^2 /
        (Fintype.card K : ℝ)^m +
      4 * ((Nat.card (Residue K M)ˣ : ℝ) * (Fintype.card K : ℝ))^2 *
        ((M.natDegree : ℝ) + 2)^2 / (Fintype.card K : ℝ)^n < (splitProduct M A : ℝ)) :
    ∃ P ∈ primes K m, ∃ Q ∈ primes K n,
      P + Q ∈ monics K n ∧ M ∣ (P + Q - A) ∧ (P + Q).coeff (n - 1) = b := by
  letI := unitClassFintype M hM.ne_zero
  have he : Nat.card (Residue K M)ˣ = Fintype.card (UnitClass M) :=
    Nat.card_eq_fintype_card (α := UnitClass M)
  apply polynomial_sum_in_residue_with_nextCoeff M hM weil A b (by omega) hmn hd
  rw [admissible_card_eq_splitProduct M A hM.ne_zero]
  simpa only [groupSize, he] using budget

/-- The simpler width threshold using a certified fraction of the explicit local count. -/
theorem polynomial_sum_in_residue_of_crt_width (M : Poly K) (hM : M.Monic)
    (weil : WeilDirichletFqT K) (A : Poly K) {m n : ℕ}
    (hmn : m < n) (hd : M.natDegree < m) {s : ℝ} (hs : 0 < s)
    (localBudget : s * (Nat.card (Residue K M)ˣ : ℝ) ≤ (splitProduct M A : ℝ))
    (width : 32 * (m : ℝ)^2 ≤ s * (Fintype.card K : ℝ)^(m-M.natDegree)) :
    ∃ P ∈ primes K m, ∃ Q ∈ primes K n,
      P + Q ∈ monics K n ∧ M ∣ (P + Q - A) := by
  apply polynomial_sum_in_residue_of_width M hM weil A hmn hd hs _ width
  have he : Nat.card {u : (Residue K M)ˣ // IsUnit (residueMap M A - u.val)} =
      splitProduct M A := polynomial_crt_unit_split_count_explicit M A hM.ne_zero
  rw [he]
  exact localBudget

#print axioms admissible_card_eq_splitProduct
#print axioms polynomial_sum_in_residue_of_crt
#print axioms polynomial_sum_in_residue_with_nextCoeff_of_crt
#print axioms polynomial_sum_in_residue_of_crt_width

end
end BinaryPrimeSums.ResidueClasses
