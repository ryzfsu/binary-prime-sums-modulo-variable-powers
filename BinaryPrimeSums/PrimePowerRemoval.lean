/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.Core.PrincipalEuler

@[expose] public section

namespace BinaryPrimeSums.ArithmeticEuler
noncomputable section

local notation "F₃" => ZMod 3

/-- The degree-weighted number of primes is bounded by the full Euler coefficient. -/
theorem weighted_prime_card_le (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * (primes F₃ d).card ≤ (3 : ℝ)^d := by
  classical
  have hc : (∑ e ∈ d.divisors, ((primes F₃ e).card : ℂ) * e) = (3 : ℂ)^d := by
    simpa [primePowerCoeff, ZMod.card, nsmul_eq_mul] using
      (primePowerCoeff_one (K := F₃) d hd)
  have h : (∑ e ∈ d.divisors, ((primes F₃ e).card : ℝ) * e) = (3 : ℝ)^d := by
    apply Complex.ofReal_injective
    push_cast
    exact hc
  rw [← h, mul_comm]
  exact Finset.single_le_sum (f := fun e : ℕ => ((primes F₃ e).card : ℝ) * e)
    (fun e _ => by positivity) (Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩)

theorem pow_half_le_sqrt_pow (j : ℕ) :
    (3 : ℝ)^(j / 2) ≤ Real.sqrt 3 ^ j := by
  have hsq : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  nth_rw 1 [← hsq]
  rw [← pow_mul]
  exact pow_le_pow_right₀ hs (show 2 * (j / 2) ≤ j by omega)

private theorem sum_three_pow_le (m : ℕ) :
    (∑ d ∈ Finset.range (m + 1), (3 : ℝ)^d) ≤ (3 / 2 : ℝ) * 3^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ (3 : ℝ) m]
    linarith

/-- Removing the proper prime powers costs at most (3/2) times the square-root scale. -/
theorem norm_primePowerCoeff_sub_weighted_primes_le (w : Poly F₃ → ℂ)
    (j : ℕ) (hj : 0 < j) (hw : ∀ d : ℕ, ∀ P ∈ primes F₃ d, ‖w P‖ ≤ 1) :
    ‖primePowerCoeff w j - (j : ℂ) * (∑ P ∈ primes F₃ j, w P)‖ ≤
      (3 / 2 : ℝ) * Real.sqrt 3 ^ j := by
  classical
  let terms (d : ℕ) : ℂ := ∑ P ∈ primes F₃ d, (d : ℂ) * w P ^ (j / d)
  have hjmem : j ∈ j.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hj.ne'⟩
  have hterm : terms j = (j : ℂ) * (∑ P ∈ primes F₃ j, w P) := by
    simp [terms, Nat.div_self hj, Finset.mul_sum]
  have hsplit : primePowerCoeff w j - (j : ℂ) * (∑ P ∈ primes F₃ j, w P) =
      ∑ d ∈ j.divisors.erase j, terms d := by
    change (∑ d ∈ j.divisors, terms d) - _ = _
    rw [← hterm]
    apply sub_eq_iff_eq_add.mpr
    exact (Finset.sum_erase_add j.divisors terms hjmem).symm
  rw [hsplit]
  calc
    _ ≤ ∑ d ∈ j.divisors.erase j, ‖terms d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ j.divisors.erase j, (3 : ℝ)^d := by
      apply Finset.sum_le_sum
      intro d hd
      have hddiv := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddiv hj
      calc
        _ ≤ ∑ P ∈ primes F₃ d, ‖(d : ℂ) * w P ^ (j / d)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ primes F₃ d, (d : ℝ) := by
          apply Finset.sum_le_sum
          intro P hP
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          simpa using mul_le_mul_of_nonneg_left
            (pow_le_one₀ (n := j / d) (norm_nonneg _) (hw d P hP))
            (Nat.cast_nonneg (α := ℝ) d)
        _ = (d : ℝ) * (primes F₃ d).card := by
          simp [nsmul_eq_mul, mul_comm]
        _ ≤ _ := weighted_prime_card_le d hdpos
    _ ≤ ∑ d ∈ Finset.range (j / 2 + 1), (3 : ℝ)^d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro d hd
      have hddiv := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)).1
      obtain ⟨e, he⟩ := hddiv
      have hne := Finset.ne_of_mem_erase hd
      have he2 : 2 ≤ e := by
        by_contra! h
        interval_cases e <;> simp_all
      have hle : d * 2 ≤ j := he.symm ▸ Nat.mul_le_mul_left d he2
      exact Finset.mem_range.mpr (by omega)
    _ ≤ (3 / 2 : ℝ) * 3^(j / 2) := sum_three_pow_le _
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_half_le_sqrt_pow j) (by norm_num)

end
end BinaryPrimeSums.ArithmeticEuler

#print axioms BinaryPrimeSums.ArithmeticEuler.norm_primePowerCoeff_sub_weighted_primes_le
