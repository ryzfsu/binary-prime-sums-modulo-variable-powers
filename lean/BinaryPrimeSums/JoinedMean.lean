/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.MeanInput
public import BinaryPrimeSums.Core.HayesLogDerivative
public import BinaryPrimeSums.TernaryPrincipal
public import BinaryPrimeSums.Core.UnitNorm

@[expose] public section

namespace BinaryPrimeSums.Ternary

/-- A list of inverse roots contributes at most its length times the Weil scale. -/
theorem inverseRootSum_norm (roots : List ℂ) (j k : ℕ)
    (hlength : roots.length ≤ k)
    (hroots : ∀ a ∈ roots, ‖a‖ = Real.sqrt 3 ∨ ‖a‖ = 1) :
    ‖(roots.map (fun a => a ^ j)).sum‖ ≤ (k : ℝ) * (Real.sqrt 3)^j := by
  have sqrt_ge_one : 1 ≤ Real.sqrt 3 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 3)
  have length_bound (rs : List ℂ)
      (hrs : ∀ a ∈ rs, ‖a‖ = Real.sqrt 3 ∨ ‖a‖ = 1) :
      ‖(rs.map (fun a => a ^ j)).sum‖ ≤ (rs.length : ℝ) * (Real.sqrt 3)^j := by
    induction rs with
    | nil => simp
    | cons a rs ih =>
      have ha : ‖a ^ j‖ ≤ (Real.sqrt 3)^j := by
        rw [norm_pow]
        apply pow_le_pow_left₀ (norm_nonneg _)
        rcases hrs a (by simp) with h | h
        · exact h.le
        · rw [h]
          exact sqrt_ge_one
      have htail := ih (fun b hb => hrs b (List.mem_cons_of_mem a hb))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ ‖a^j‖ + ‖(rs.map (fun b => b^j)).sum‖ := norm_add_le _ _
        _ ≤ (Real.sqrt 3)^j + (rs.length : ℝ) * (Real.sqrt 3)^j :=
          add_le_add ha htail
        _ = ((rs.length : ℝ) + 1) * (Real.sqrt 3)^j := by ring
  exact (length_bound roots hroots).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hlength) (by positivity))

/-- Removing the proper prime powers costs at most three halves of the Weil scale. -/
theorem primeSum_norm_of_inverseRoots (primeSum error : ℂ) (roots : List ℂ) (j k : ℕ)
    (hlength : roots.length ≤ k)
    (hroots : ∀ a ∈ roots, ‖a‖ = Real.sqrt 3 ∨ ‖a‖ = 1)
    (hformula : primeSum + error = -(roots.map (fun a => a^j)).sum)
    (herror : ‖error‖ ≤ (3 / 2 : ℝ) * (Real.sqrt 3)^j) :
    ‖primeSum‖ ≤ ((k : ℝ) + 3 / 2) * (Real.sqrt 3)^j := by
  have h := inverseRootSum_norm roots j k hlength hroots
  have hp : primeSum = -(roots.map (fun a => a^j)).sum - error :=
    eq_sub_of_add_eq hformula
  calc
    ‖primeSum‖ ≤ ‖(roots.map (fun a => a^j)).sum‖ + ‖error‖ := by
      rw [hp]
      simpa only [norm_neg] using (norm_sub_le (-(roots.map (fun a => a^j)).sum) error)
    _ ≤ (k : ℝ) * (Real.sqrt 3)^j + (3 / 2 : ℝ) * (Real.sqrt 3)^j := add_le_add h herror
    _ = _ := by ring

/-- The root bound and prime-power error fit within the degree when three degrees are available. -/
theorem primeSum_norm_of_degree_gap (primeSum error : ℂ) (roots : List ℂ) (j k : ℕ)
    (hgap : k + 3 ≤ j)
    (hlength : roots.length ≤ k)
    (hroots : ∀ a ∈ roots, ‖a‖ = Real.sqrt 3 ∨ ‖a‖ = 1)
    (hformula : primeSum + error = -(roots.map (fun a => a^j)).sum)
    (herror : ‖error‖ ≤ (3 / 2 : ℝ) * (Real.sqrt 3)^j) :
    ‖primeSum‖ ≤ (j : ℝ) * (Real.sqrt 3)^j := by
  have hj : (k : ℝ) + 3 ≤ (j : ℝ) := by exact_mod_cast hgap
  exact (primeSum_norm_of_inverseRoots primeSum error roots j k hlength hroots
    hformula herror).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end BinaryPrimeSums.Ternary

#print axioms BinaryPrimeSums.Ternary.inverseRootSum_norm
#print axioms BinaryPrimeSums.Ternary.primeSum_norm_of_inverseRoots
#print axioms BinaryPrimeSums.Ternary.primeSum_norm_of_degree_gap

open Polynomial

open scoped BigOperators

namespace BinaryPrimeSums.Ternary
open ArithmeticEuler

theorem weighted_prime_bound_of_roots (k j : ℕ) (hj : 0 < j)
    (χ : DirichletChar K (Polynomial.X ^ k)) (rs : List ℂ) (hlen : rs.length ≤ k)
    (habs : ∀ a ∈ rs, ‖a‖ = Real.sqrt 3 ∨ ‖a‖ = 1)
    (hcoeff : ∀ n, (inverseRootPolynomial rs).coeff n =
      dirichletLCoeff K (toHayes K χ) n) :
    ‖(j : ℂ) * ∑ P ∈ primes K j, hayesValue K (toHayes K χ) P‖ ≤
      ((k : ℝ) + 3/2) * (Real.sqrt 3)^j := by
  classical
  let w := hayesValue K (toHayes K χ)
  let p := (j : ℂ) * ∑ P ∈ primes K j, w P
  have he := norm_primePowerCoeff_sub_weighted_primes_le w j hj
    (fun _ P _ => dirichletWeight_norm_le_one k χ P)
  apply primeSum_norm_of_inverseRoots p (ArithmeticEuler.primePowerCoeff w j - p) rs j k
  · exact hlen
  · exact habs
  · have heq : p + (ArithmeticEuler.primePowerCoeff w j - p) = ArithmeticEuler.primePowerCoeff w j := by abel
    rw [heq]
    exact hayes_log_derivative _ _ hcoeff j hj
  · exact he

theorem characterInput_of_weil (weil : WeilDirichletFqT K) : CharacterInput := by
  classical
  refine ⟨?_, ternary_degree_mul_primes_card_lower⟩
  intro k j hj χ hχ
  let M : Poly K := Polynomial.X ^ k
  have hχ' : toHayes K χ ≠ 1 := by
    intro h
    apply hχ
    ext a
    exact congrArg (fun ψ : HayesChar K M => ψ (a, 0)) h
  obtain ⟨rs, hlen, habs, hcoeff⟩ := weil M (monic_X.pow k) (toHayes K χ) hχ'
  exact weighted_prime_bound_of_roots k j hj χ rs (by simpa [M] using hlen)
    (by simpa [K, ZMod.card] using habs) hcoeff

end BinaryPrimeSums.Ternary
#print axioms BinaryPrimeSums.Ternary.characterInput_of_weil

namespace BinaryPrimeSums.Ternary
open ArithmeticEuler

def OrdinaryRoots : Prop :=
  ∀ k : ℕ, ∀ χ : DirichletChar K (Polynomial.X ^ k), χ ≠ 1 →
    ∃ rs : List ℂ, rs.length ≤ k ∧
    (∀ a ∈ rs, ‖a‖ = Real.sqrt 3 ∨ ‖a‖ = 1) ∧
    ∀ n, (inverseRootPolynomial rs).coeff n = dirichletLCoeff K (toHayes K χ) n

theorem characterInput_of_ordinaryRoots (hr : OrdinaryRoots) : CharacterInput := by
  refine ⟨?_, ternary_degree_mul_primes_card_lower⟩
  intro k j hj χ hχ
  obtain ⟨rs, hlen, habs, hcoeff⟩ := hr k χ hχ
  exact weighted_prime_bound_of_roots k j hj χ rs hlen habs hcoeff

/-- A bound on the ordinary weighted Euler coefficients suffices directly. -/
def OrdinaryMomentBound : Prop :=
  ∀ k j : ℕ, 0 < j → ∀ χ : DirichletChar K (Polynomial.X ^ k), χ ≠ 1 →
    ‖ArithmeticEuler.primePowerCoeff (hayesValue K (toHayes K χ)) j‖ ≤ (k : ℝ) * (Real.sqrt 3)^j

theorem characterInput_of_ordinaryMomentBound (hm : OrdinaryMomentBound) : CharacterInput := by
  classical
  refine ⟨?_, ternary_degree_mul_primes_card_lower⟩
  intro k j hj χ hχ
  let w := hayesValue K (toHayes K χ)
  let p := (j : ℂ) * ∑ P ∈ primes K j, w P
  let c := ArithmeticEuler.primePowerCoeff w j
  have he := norm_primePowerCoeff_sub_weighted_primes_le w j hj
    (fun _ P _ => dirichletWeight_norm_le_one k χ P)
  change ‖p‖ ≤ _
  calc
    ‖p‖ = ‖c - (c-p)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖c‖ + ‖c-p‖ := norm_sub_le _ _
    _ ≤ (k : ℝ) * (Real.sqrt 3)^j + (3/2) * (Real.sqrt 3)^j :=
      add_le_add (hm k j hj χ hχ) he
    _ = _ := by ring

end BinaryPrimeSums.Ternary
#print axioms BinaryPrimeSums.Ternary.characterInput_of_ordinaryRoots
#print axioms BinaryPrimeSums.Ternary.characterInput_of_ordinaryMomentBound
