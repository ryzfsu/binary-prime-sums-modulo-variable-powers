/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.PrimePowerRemoval

@[expose] public section

namespace BinaryPrimeSums.ArithmeticEuler

/-- The full Euler coefficient gives a lower bound for the number of monic
irreducibles over the ternary field after removing the proper prime powers. -/
theorem ternary_degree_mul_primes_card_lower (j : ℕ) (hj : 0 < j) :
    (3 : ℝ)^j - (3 / 2) * (Real.sqrt 3)^j ≤
      (j : ℝ) * (primes (ZMod 3) j).card := by
  classical
  have h := norm_primePowerCoeff_sub_weighted_primes_le
    (fun _ => (1 : ℂ)) j hj (by simp)
  rw [primePowerCoeff_one j hj] at h
  have hr : (((3 : ℕ) : ℂ)^j).re = (3 : ℝ)^j := by
    change ((↑(3 : ℝ) : ℂ)^j).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simpa only [ZMod.card, Finset.sum_const, nsmul_eq_mul, mul_one,
    Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, hr,
    zero_mul, sub_zero] using
    (sub_le_comm.mp ((Complex.re_le_norm _).trans h))

end BinaryPrimeSums.ArithmeticEuler

#print axioms BinaryPrimeSums.ArithmeticEuler.ternary_degree_mul_primes_card_lower
