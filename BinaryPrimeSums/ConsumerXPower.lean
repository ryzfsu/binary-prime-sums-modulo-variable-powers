/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.PrimeSumsInResidueClasses
public import BinaryPrimeSums.CRTLocal

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums

noncomputable section

def WeilDirichletFqXPower (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ (k : ℕ) (χ : DirichletChar K (X ^ k)), χ ≠ 1 →
    ∃ roots : List ℂ, roots.length ≤ k - 1 ∧
      (∀ α ∈ roots, ‖α‖ ≤ Real.sqrt (Fintype.card K)) ∧
      ∀ n, (inverseRootPolynomial roots).coeff n = dirichletLCoeff K (toHayes K χ) n

private theorem inverseRootSum_norm_radius (q : ℝ) (roots : List ℂ) (j k : ℕ)
    (hlength : roots.length ≤ k)
    (hroots : ∀ a ∈ roots, ‖a‖ ≤ Real.sqrt q) :
    ‖(roots.map (fun a => a ^ j)).sum‖ ≤ (k : ℝ) * (Real.sqrt q)^j := by
  have length_bound (rs : List ℂ)
      (hrs : ∀ a ∈ rs, ‖a‖ ≤ Real.sqrt q) :
      ‖(rs.map (fun a => a ^ j)).sum‖ ≤ (rs.length : ℝ) * (Real.sqrt q)^j := by
    induction rs with
    | nil => simp
    | cons a rs ih =>
      have ha : ‖a ^ j‖ ≤ (Real.sqrt q)^j := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hrs a (by simp)) _
      have htail := ih (fun b hb => hrs b (List.mem_cons_of_mem a hb))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ ‖a^j‖ + ‖(rs.map (fun b => b^j)).sum‖ := norm_add_le _ _
        _ ≤ (Real.sqrt q)^j + (rs.length : ℝ) * (Real.sqrt q)^j :=
          add_le_add ha htail
        _ = ((rs.length : ℝ) + 1) * (Real.sqrt q)^j := by ring
  exact (length_bound roots hroots).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hlength) (by positivity))

private theorem primeSum_norm_radius (q : ℝ) (primeSum error : ℂ) (roots : List ℂ) (j k : ℕ)
    (hlength : roots.length ≤ k)
    (hroots : ∀ a ∈ roots, ‖a‖ ≤ Real.sqrt q)
    (hformula : primeSum + error = -(roots.map (fun a => a^j)).sum)
    (herror : ‖error‖ ≤ (2 : ℝ) * (Real.sqrt q)^j) :
    ‖primeSum‖ ≤ ((k : ℝ) + 2) * (Real.sqrt q)^j := by
  have h := inverseRootSum_norm_radius q roots j k hlength hroots
  have hp : primeSum = -(roots.map (fun a => a^j)).sum - error :=
    eq_sub_of_add_eq hformula
  calc
    ‖primeSum‖ ≤ ‖(roots.map (fun a => a^j)).sum‖ + ‖error‖ := by
      rw [hp]
      simpa only [norm_neg] using (norm_sub_le (-(roots.map (fun a => a^j)).sum) error)
    _ ≤ (k : ℝ) * (Real.sqrt q)^j + (2 : ℝ) * (Real.sqrt q)^j := add_le_add h herror
    _ = _ := by ring

variable {K : Type*} [Field K] [Fintype K]

theorem weighted_dirichletPrime_bound_of_xpower (weil : WeilDirichletFqXPower K)
    (k : ℕ) {j : ℕ} (hj : 0 < j) (χ : DirichletChar K (X ^ k)) (hχ : χ ≠ 1) :
    ‖(j : ℂ) * ∑ P ∈ primes K j, hayesValue K (toHayes K χ) P‖ ≤
      ((k : ℝ) + 2) * (Real.sqrt (Fintype.card K)) ^ j := by
  classical
  obtain ⟨rs, hlen, habs, hcoeff⟩ := weil k χ hχ
  let w := hayesValue K (toHayes K χ)
  let p := (j : ℂ) * ∑ P ∈ primes K j, w P
  have hM : ((X : Poly K) ^ k).Monic := monic_X.pow k
  have he := ArithmeticEuler.norm_primePowerCoeff_sub_weighted_primes_le_univ w j hj
    (fun _ P _ => hayesValue_norm_le_one_of_monic hM (toHayes K χ) P)
  apply primeSum_norm_radius _ p (ArithmeticEuler.primePowerCoeff w j - p) rs j _
    (hlen.trans (Nat.sub_le _ _)) habs _ he
  have heq : p + (ArithmeticEuler.primePowerCoeff w j - p) =
      ArithmeticEuler.primePowerCoeff w j := by abel
  rw [heq]
  exact hayes_log_derivative _ _ hcoeff j hj

namespace ResidueClasses

theorem _root_.BinaryPrimeSums.prime_sums_mod_X_pow_of_root_bound (hq : 3 ≤ Fintype.card K) :
    WeilDirichletFqXPower K → PrimeSumsInResidueClasses K := by
  classical
  intro weil n k hn hk width A
  by_cases hz : k = 0
  · subst k
    exact adjacent_sum_unit_modulus (by omega) (by omega) A
  have hkp : 0 < k := by omega
  have gap := adjacent_degree_gap hq hn hk width
  let M := (X : Poly K)^k
  have hM : M.Monic := monic_X.pow k
  letI := unitClassFintype M hM.ne_zero
  have hu : Nat.card (Residue K M)ˣ = Fintype.card K ^ (k - 1) * (Fintype.card K - 1) :=
    xpow_units_card hkp
  have hs : Fintype.card K ^ (k - 1) * (Fintype.card K - 2) ≤ (admissible M A).card := by
    rw [admissible_card_eq_natCard]
    exact xpow_split_card_lower hkp A
  have huR : (Nat.card (Residue K M)ˣ : ℝ) =
      (Fintype.card K : ℝ) ^ (k - 1) * ((Fintype.card K : ℝ) - 1) := by
    rw [hu, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ Fintype.card K by omega)]
    norm_cast
  have hsR : (Fintype.card K : ℝ) ^ (k - 1) * ((Fintype.card K : ℝ) - 2) ≤
      ((admissible M A).card : ℝ) := by
    have h : ((Fintype.card K ^ (k - 1) * (Fintype.card K - 2) : ℕ) : ℝ) ≤
        ((admissible M A).card : ℝ) := by exact_mod_cast hs
    simpa only [Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (show 2 ≤ Fintype.card K by omega), Nat.cast_ofNat] using h
  have hGroup : groupSize M = (Nat.card (Residue K M)ˣ : ℝ) := by
    exact_mod_cast (Nat.card_eq_fintype_card (α := UnitClass M)).symm
  have hdM : M.natDegree < n - 1 := by simpa [M, natDegree_X_pow] using (show k < n - 1 by omega)
  apply polynomial_sum_in_residue_of_prime_bounds M hM A (by omega)
    (show n - 1 < n by omega) hdM
  · intro j hj χ hχ
    have hjp : 0 < j := by rcases hj with hj | hj <;> omega
    simpa only [M, natDegree_X_pow] using
      weighted_dirichletPrime_bound_of_xpower weil k hjp χ hχ
  · simp only [show M.natDegree = k by simp [M, natDegree_X_pow]]
    change 4 * groupSize M ^ 2 * ((k : ℝ) + 2)^2 / (Fintype.card K : ℝ)^(n-1) +
        4 * groupSize M ^ 2 * ((k : ℝ) + 2)^2 / (Fintype.card K : ℝ)^n <
        ((admissible M A).card : ℝ)
    rw [hGroup, huR]
    exact (residue_class_width_budget hq hkp gap width).trans_le hsR

#print axioms weighted_dirichletPrime_bound_of_xpower
#print axioms BinaryPrimeSums.prime_sums_mod_X_pow_of_root_bound

end ResidueClasses
end
end BinaryPrimeSums
