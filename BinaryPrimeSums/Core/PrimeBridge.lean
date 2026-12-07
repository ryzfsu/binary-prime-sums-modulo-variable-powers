/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.Core.Statements

@[expose] public section

namespace BinaryPrimeSums
open scoped BigOperators
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

/-- A degree weight restricted to irreducible polynomials. -/
def irrWeight (j : ℕ) (P : Poly K) : ℕ := by
  classical
  exact if Irreducible P then j else 0

theorem reflected_weighted_count (n : ℕ) (F : Poly K) :
    (∑ P ∈ monics K (n-1), irrWeight K (n-1) P * irrWeight K n (F-P))
      = ((n-1)*n) * reprCount K n F := by
  classical
  unfold reprCount primes
  simp only [Finset.sum_filter, Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  by_cases h : Irreducible P <;> by_cases h' : Irreducible (F-P) <;>
    simp [irrWeight, h, h']

end
end BinaryPrimeSums
#print axioms BinaryPrimeSums.reflected_weighted_count

namespace BinaryPrimeSums
open Polynomial

/-- Finite logarithmic differentiation at every regular evaluation point. -/
theorem inverse_root_log_derivative (roots : List ℂ) (z : ℂ)
    (hz : ∀ a ∈ roots, 1 - a*z ≠ 0) :
    (inverseRootPolynomial roots).derivative.eval z /
        (inverseRootPolynomial roots).eval z =
      (roots.map (fun a => -a / (1-a*z))).sum := by
  have hnonzero (rs : List ℂ) (hr : ∀ a ∈ rs, 1-a*z ≠ 0) :
      (inverseRootPolynomial rs).eval z ≠ 0 := by
    induction rs with
    | nil => simp [inverseRootPolynomial]
    | cons a rs ih =>
      simp only [inverseRootPolynomial, List.map_cons, List.prod_cons, eval_mul,
        eval_sub, eval_one, eval_C, eval_X]
      exact mul_ne_zero (hr a (by simp)) (ih (fun b hb => hr b (by simp [hb])))
  induction roots with
  | nil => simp [inverseRootPolynomial]
  | cons a rs ih =>
    have ha := hz a (by simp)
    have ht : ∀ b ∈ rs, 1-b*z ≠ 0 := fun b hb => hz b (by simp [hb])
    have hval := hnonzero rs ht
    rw [List.map_cons, List.sum_cons, ← ih ht]
    change (derivative ((1-C a*X)*inverseRootPolynomial rs)).eval z /
        (((1-C a*X)*inverseRootPolynomial rs).eval z) = _
    simp only [derivative_mul, derivative_sub, derivative_one, derivative_C, derivative_X,
      zero_mul, one_mul, mul_one, zero_add, zero_sub, eval_add, eval_mul, eval_neg,
      eval_C, eval_sub, eval_one, eval_X]
    field_simp
    <;> ring

end BinaryPrimeSums
#print axioms BinaryPrimeSums.inverse_root_log_derivative
