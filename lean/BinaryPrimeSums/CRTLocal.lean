/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.ResidueCRT

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.ResidueClasses

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

private theorem fraction_to_square {holes H B L : ℝ} (hH : 0 < H) (hL : 0 < L)
    (h : holes / H ≤ H * (B / L)^2) : holes * L^2 ≤ H^2 * B^2 := by
  have h₁ := (div_le_iff₀ hH).mp h
  have heq : H * (B / L)^2 * H = (H^2 * B^2) / L^2 := by
    field_simp
  rw [heq] at h₁
  have h' := (le_div_iff₀ (pow_pos hL 2)).mp h₁
  exact h'

/-- A square-loss bound for the number of missing finite residue classes. -/
theorem finite_holes_le_of_prime_bound (M : Poly K) [Fintype (UnitClass M)] (hM : M.Monic)
    {j : ℕ} (hj : 0 < j) (hd : M.natDegree < j)
    (primeBound : ∀ (χ : DirichletChar K M), χ ≠ 1 →
      ‖(j : ℂ) * ∑ P ∈ primes K j, hayesValue K (toHayes K χ) P‖ ≤
        ((M.natDegree : ℝ) + 2) * (Real.sqrt (Fintype.card K)) ^ j) :
    (finiteHoles K M j : ℝ) ≤
      4 * groupSize M ^ 2 * ((M.natDegree : ℝ) + 2)^2 / (Fintype.card K : ℝ)^j := by
  have hq : (0 : ℝ) < Fintype.card K := by positivity
  have hH : 0 < groupSize M := by positivity
  have h := finite_holes_fraction K M hM j hd
    (B := ((M.natDegree : ℝ) + 2) * (Real.sqrt (Fintype.card K)) ^ j)
    (L := (Fintype.card K : ℝ)^j / 2) (by positivity) (by positivity)
    (ArithmeticEuler.half_pow_le_degree_mul_primes_card j hj) primeBound
  exact holes_le_square_loss hq hH (fraction_to_square hH (by positivity) h)

private theorem exists_prime_of_finite_count_ne_zero {M : Poly K} {j : ℕ} {u : UnitClass M}
    (h : finitePrimeCount K M j u ≠ 0) :
    ∃ P ∈ primes K j, residueMap M P = u.toMul.val := by
  classical
  obtain ⟨P, hP⟩ := (Finset.card_ne_zero.mp h)
  exact ⟨P, (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2⟩

/-- The finite-modulus existence criterion, with the exact admissible split count. -/
theorem polynomial_sum_in_residue_of_prime_bounds (M : Poly K) [Fintype (UnitClass M)] (hM : M.Monic)
    (A : Poly K) {m n : ℕ}
    (hm : 0 < m) (hmn : m < n) (hd : M.natDegree < m)
    (primeBound : ∀ j : ℕ, (j = m ∨ j = n) →
      ∀ (χ : DirichletChar K M), χ ≠ 1 →
        ‖(j : ℂ) * ∑ P ∈ primes K j, hayesValue K (toHayes K χ) P‖ ≤
          ((M.natDegree : ℝ) + 2) * (Real.sqrt (Fintype.card K)) ^ j)
    (budget :
      4 * groupSize M ^ 2 * ((M.natDegree : ℝ) + 2)^2 / (Fintype.card K : ℝ)^m +
      4 * groupSize M ^ 2 * ((M.natDegree : ℝ) + 2)^2 / (Fintype.card K : ℝ)^n <
        ((admissible M A).card : ℝ)) :
    ∃ P ∈ primes K m, ∃ Q ∈ primes K n,
      P + Q ∈ monics K n ∧ M ∣ (P + Q - A) := by
  classical
  let S := Finset.univ.filter (fun u : UnitClass M => finitePrimeCount K M m u = 0)
  let U := Finset.univ.filter (fun u : UnitClass M => finitePrimeCount K M n u = 0)
  let e : UnitClass M ↪ UnitClass M × Unit :=
    ⟨fun u => (u, ()), fun _ _ h => congrArg Prod.fst h⟩
  let T := U.map e
  have hcardT : T.card = finiteHoles K M n := Finset.card_map e
  have ht : (S.card : ℝ) + T.card < ((admissible M A).card : ℝ) := by
    rw [hcardT]
    exact (add_le_add (finite_holes_le_of_prime_bound M hM hm hd (primeBound m (Or.inl rfl)))
      (finite_holes_le_of_prime_bound M hM (by omega) (by omega)
        (primeBound n (Or.inr rfl)))).trans_lt budget
  have short : ∀ u ∉ S, ∃ P ∈ primes K m, residueMap M P = u.toMul.val := by
    intro u hu
    apply exists_prime_of_finite_count_ne_zero
    simpa [S] using hu
  have long : ∀ v ∉ T, ∃ Q ∈ primes K n, residueMap M Q = v.1.toMul.val ∧ () = v.2 := by
    intro v hv
    obtain ⟨Q, hQ, hqr⟩ := exists_prime_of_finite_count_ne_zero (M := M) (j := n)
      (u := v.1) (by
        intro hz
        apply hv
        apply Finset.mem_map.mpr
        exact ⟨v.1, by simp [U, hz], Prod.ext rfl (Subsingleton.elim ..)⟩)
    exact ⟨Q, hQ, hqr, Subsingleton.elim ..⟩
  obtain ⟨P, hP, Q, hQ, hmon, heq, _⟩ :=
    exists_box_of_holes M A hmn (fun _ => ()) S T short long (Good := fun _ => True)
      (fun _ => ()) (fun _ _ _ _ _ => trivial) (by exact_mod_cast ht)
  refine ⟨P, hP, Q, hQ, hmon, Ideal.mem_span_singleton.mp ?_⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, heq, sub_self])

variable [DecidableEq K]

/-- An explicit finite-modulus threshold in terms of the prime-power factorization. -/
theorem polynomial_sum_in_residue_of_crt_prime_bounds (M : Poly K) (hM : M.Monic)
    (A : Poly K) {m n : ℕ}
    (hmn : m < n) (hd : M.natDegree < m)
    (primeBound : ∀ j : ℕ, (j = m ∨ j = n) →
      ∀ (χ : DirichletChar K M), χ ≠ 1 →
        ‖(j : ℂ) * ∑ P ∈ primes K j, hayesValue K (toHayes K χ) P‖ ≤
          ((M.natDegree : ℝ) + 2) * (Real.sqrt (Fintype.card K)) ^ j)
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
  apply polynomial_sum_in_residue_of_prime_bounds M hM A (by omega) hmn hd primeBound
  rw [admissible_card_eq_splitProduct M A hM.ne_zero]
  simpa only [groupSize, he] using budget

#print axioms finite_holes_le_of_prime_bound
#print axioms polynomial_sum_in_residue_of_crt_prime_bounds

end
end BinaryPrimeSums.ResidueClasses
