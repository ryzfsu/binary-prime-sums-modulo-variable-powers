/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.ResidueCRT
public import BinaryPrimeSums.Core.ResidueSmallDegrees
public import BinaryPrimeSums.FqLocalSplit
public import BinaryPrimeSums.FqWidthBudget

@[expose] public section

open Polynomial
namespace BinaryPrimeSums.ResidueClasses
noncomputable section

def PrimeSumsInResidueClasses (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ n k : ℕ, 7 ≤ n → k ≤ n →
    (4 * Fintype.card K + 10) * n^2 ≤ (Fintype.card K)^(n-k) →
    ∀ A : Poly K, ∃ P ∈ primes K (n-1), ∃ Q ∈ primes K n,
      P + Q ∈ monics K n ∧ X^k ∣ (P + Q - A)

variable {K : Type*} [Field K] [Fintype K]

private theorem primes_nonempty {j : ℕ} (hj : 0 < j) : (primes K j).Nonempty := by
  classical
  apply Finset.card_pos.mp
  have hl := ArithmeticEuler.half_pow_le_degree_mul_primes_card (K := K) j hj
  have hq : (0 : ℝ) < (Fintype.card K : ℝ) := by positivity
  have hpos : (0 : ℝ) < (j : ℝ) * (primes K j).card :=
    (div_pos (pow_pos hq j) (by norm_num)).trans_le hl
  by_contra! h
  have hz : (primes K j).card = 0 := by omega
  simp [hz] at hpos

theorem adjacent_sum_unit_modulus {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (A : Poly K) :
    ∃ P ∈ primes K m, ∃ Q ∈ primes K n,
      P + Q ∈ monics K n ∧ X^0 ∣ (P + Q - A) := by
  classical
  obtain ⟨P, hP⟩ := primes_nonempty (K := K) hm
  obtain ⟨Q, hQ⟩ := primes_nonempty (K := K) (hm.trans hmn)
  refine ⟨P, hP, Q, hQ, ?_, by simp⟩
  obtain ⟨_, hp, _⟩ := ArithmeticEuler.mem_primes_iff.mp hP
  obtain ⟨hqmon, hq, _⟩ := ArithmeticEuler.mem_primes_iff.mp hQ
  have hpcoeff : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (hp ▸ hmn)
  have hqcoeff : Q.coeff n = 1 := hq ▸ hqmon.coeff_natDegree
  have hc : (P + Q).coeff n = 1 := by simp [coeff_add, hpcoeff, hqcoeff]
  have hdeg : (P + Q).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact (natDegree_add_le (p := P) (q := Q)).trans (max_le (hp ▸ hmn.le) hq.le)
    · simp [hc]
  exact ArithmeticEuler.mem_monics_iff.mpr ⟨by simpa [Monic, leadingCoeff, hdeg] using hc, hdeg⟩

/-- The all-field residue-progression conclusion from the frozen Dirichlet–Hayes Weil input. -/
theorem prime_sums_in_residue_classes_of_weil (hq : 3 ≤ Fintype.card K) :
    WeilDirichletFqT K → PrimeSumsInResidueClasses K := by
  classical
  intro weil n k hn hk width A
  by_cases hz : k = 0
  · subst k
    exact adjacent_sum_unit_modulus (by omega) (by omega) A
  have hkp : 0 < k := by omega
  have gap := adjacent_degree_gap hq hn hk width
  let M := (X : Poly K)^k
  have hM : M.Monic := monic_X.pow k
  have hdeg : M.natDegree = k := by simp [M]
  letI := unitClassFintype M hM.ne_zero
  have hu : Nat.card (Residue K M)ˣ = Fintype.card K ^ (k - 1) * (Fintype.card K - 1) :=
    xpow_units_card hkp
  have hs : Fintype.card K ^ (k - 1) * (Fintype.card K - 2) ≤ splitProduct M A := by
    rw [← admissible_card_eq_splitProduct M A hM.ne_zero, admissible_card_eq_natCard]
    exact xpow_split_card_lower hkp A
  have huR : (Nat.card (Residue K M)ˣ : ℝ) =
      (Fintype.card K : ℝ) ^ (k - 1) * ((Fintype.card K : ℝ) - 1) := by
    rw [hu, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ Fintype.card K by omega)]
    norm_cast
  have hsR : (Fintype.card K : ℝ) ^ (k - 1) * ((Fintype.card K : ℝ) - 2) ≤
      (splitProduct M A : ℝ) := by
    have h : ((Fintype.card K ^ (k - 1) * (Fintype.card K - 2) : ℕ) : ℝ) ≤
        (splitProduct M A : ℝ) := by exact_mod_cast hs
    simpa only [Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (show 2 ≤ Fintype.card K by omega), Nat.cast_ofNat] using h
  apply polynomial_sum_in_residue_of_crt M hM weil A (show n-1 < n by omega)
    (show M.natDegree < n-1 by omega)
  rw [hdeg, huR]
  exact (residue_class_width_budget hq hkp gap width).trans_le hsR

#print prime_sums_in_residue_classes_of_weil
#print axioms prime_sums_in_residue_classes_of_weil
