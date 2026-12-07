/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.ResidueResidueSize
public import BinaryPrimeSums.WidthCriterion

@[expose] public section

open Polynomial
namespace BinaryPrimeSums.ResidueClasses
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- A uniform width criterion expressed using a lower bound for the fraction of admissible splits. -/
theorem polynomial_sum_in_residue_of_width (M : Poly K) (hM : M.Monic)
    (weil : WeilDirichletFqT K) (A : Poly K) {m n : ℕ}
    (hmn : m < n) (hd : M.natDegree < m) {s : ℝ} (hs : 0 < s)
    (localBudget : s * (Nat.card (Residue K M)ˣ : ℝ) ≤
      (Nat.card {u : (Residue K M)ˣ // IsUnit (residueMap M A - u.val)} : ℝ))
    (width : 32 * (m : ℝ)^2 ≤ s * (Fintype.card K : ℝ)^(m-M.natDegree)) :
    ∃ P ∈ primes K m, ∃ Q ∈ primes K n,
      P + Q ∈ monics K n ∧ M ∣ (P + Q - A) := by
  letI := unitClassFintype M hM.ne_zero
  have hq : (1 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.one_lt_card (α := K))
  have hH : 0 < groupSize M := by positivity
  have hloc : s * groupSize M ≤ ((admissible M A).card : ℝ) := by
    rw [admissible_card_eq_natCard]
    have hcard : Nat.card (Residue K M)ˣ = Fintype.card (UnitClass M) :=
      Nat.card_eq_fintype_card (α := UnitClass M)
    simpa only [groupSize, hcard] using localBudget
  have he := finite_width_criterion hq hd hmn hs hH.le (groupSize_le M hM.ne_zero) width
  apply polynomial_sum_in_residue M hM weil A (by omega) hmn hd
  have hp := (mul_lt_mul_of_pos_right he hH).trans_le hloc
  convert hp using 1 <;> first | rfl | ring

#print axioms polynomial_sum_in_residue_of_width

end
end BinaryPrimeSums.ResidueClasses
