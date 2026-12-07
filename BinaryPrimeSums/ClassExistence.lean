/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.MeanInput
public import BinaryPrimeSums.Missing
public import BinaryPrimeSums.UnitSupports
public import BinaryPrimeSums.ClassProjection
public import BinaryPrimeSums.Core.CenteredParseval
public import BinaryPrimeSums.TernaryUnits

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.Ternary
noncomputable section

/-- The two character estimates needed for a single power of X. -/
def CharacterInputAt (k : ℕ) : Prop :=
  (∀ j : ℕ, 0 < j → ∀ χ : DirichletChar K (X ^ k), χ ≠ 1 →
    ‖(j : ℂ) * ∑ P ∈ primes K j, hayesValue K (toHayes K χ) P‖ ≤
      ((k : ℝ) + 3 / 2) * (Real.sqrt 3)^j) ∧
  (∀ j : ℕ, 0 < j → (3 : ℝ)^j - (3/2)*(Real.sqrt 3)^j ≤
    (j : ℝ) * ((primes K j).card : ℝ))

private def holes (k j : ℕ) [Fintype (ClassResidue k)ˣ] : ℕ := by
  classical
  exact (Finset.univ.filter (fun u : (ClassResidue k)ˣ =>
    residuePrimeCount k j (u : ClassResidue k) = 0)).card

private theorem holes_fraction (k j : ℕ) (input : CharacterInputAt k) (hj : 6 ≤ j)
    [Fintype (ClassResidue k)ˣ]
    (hcard : Fintype.card (ClassResidue k)ˣ ≤ 3^k) :
    ((holes k j : ℕ) : ℝ) / Fintype.card (ClassResidue k)ˣ ≤
      (3:ℝ)^k * ((((k:ℝ)+3/2)*Real.sqrt 3^j)/((3/4)*3^j))^2 := by
  classical
  let f : Additive (ClassResidue k)ˣ → ℝ := fun u =>
    (j:ℝ) * (residuePrimeCount k j (u.toMul : ClassResidue k) : ℝ)
  have hj' : 2 ≤ j := by omega
  have hj0 : 0 < j := by omega
  have hjR : (j:ℝ) ≠ 0 := by exact_mod_cast hj0.ne'
  have hmass : (3/4:ℝ)*3^j ≤ ∑ u, f u := by
    dsimp [f]
    rw [class_prime_mass k j hj']
    exact (r356_principal_three_quarters j hj).trans (input.2 j hj0)
  have hfreq (χ : AddChar (Additive (ClassResidue k)ˣ) ℂ) (hχ : χ ≠ 1) :
      ‖classFourier f χ‖ ≤ ((k:ℝ)+3/2)*Real.sqrt 3^j := by
    unfold classFourier
    simp only [f, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [class_prime_transform k j hj' χ, ← Finset.mul_sum]
    exact input.1 j hj0 χ hχ
  let e := (Additive.ofMul : (ClassResidue k)ˣ ≃ Additive (ClassResidue k)ˣ)
  have hcardEq := Fintype.card_congr e.symm
  have hc : (Fintype.card (Additive (ClassResidue k)ˣ) : ℝ) ≤ (3:ℝ)^k := by
    rw [hcardEq]
    exact_mod_cast hcard
  have h := zero_fiber_fraction f (by positivity : (0:ℝ)<(3/4)*3^j)
    (by positivity : (0:ℝ)≤((k:ℝ)+3/2)*Real.sqrt 3^j) hmass hc hfreq
  have hzeros :
      (Finset.univ.filter (fun x : Additive (ClassResidue k)ˣ => f x = 0)).card =
      (Finset.univ.filter (fun u : (ClassResidue k)ˣ => f (e u) = 0)).card := by
    simp only [Finset.card_filter]
    exact (e.sum_comp (fun x => if f x = 0 then (1:ℕ) else 0)).symm
  rw [hzeros, hcardEq] at h
  change ((Finset.univ.filter (fun u : (ClassResidue k)ˣ =>
    (j : ℝ) * (residuePrimeCount k j (u : ClassResidue k) : ℝ) = 0)).card : ℝ) /
      Fintype.card (ClassResidue k)ˣ ≤ _ at h
  have hfilter :
      (Finset.univ.filter (fun u : (ClassResidue k)ˣ =>
        (j : ℝ) * (residuePrimeCount k j (u : ClassResidue k) : ℝ) = 0)) =
      Finset.univ.filter (fun u : (ClassResidue k)ˣ =>
        residuePrimeCount k j (u : ClassResidue k) = 0) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_eq_zero,
      hjR, false_or, Nat.cast_eq_zero]
  rw [hfilter] at h
  exact h

theorem class_exists_of_character_input_at (n k : ℕ) (hn : 7 ≤ n) (hk : k ≤ n)
    (hw : 27 * n^2 ≤ 3^(n-k)) (input : CharacterInputAt k) (A : Poly K) :
    ∃ F ∈ monics K n, InClass K k A F ∧ 0 < reprCount K n F := by
  classical
  by_cases hk0 : k = 0
  · subst k
    apply exists_of_classPairCount (by omega)
    have hpos (d : ℕ) (hd : 6 ≤ d) : 0 < (primes K d).card := by
      have hl : (0 : ℝ) < (3/4) * 3^d := by positivity
      have hm := hl.trans_le ((r356_principal_three_quarters d hd).trans (input.2 d (by omega)))
      by_contra! h
      simp [show (primes K d).card = 0 by omega] at hm
    exact classPairCount_pos_zero (hpos (n - 1) (by omega)) (hpos n (by omega))
  · letI : Finite (ClassResidue k) := by
      change Finite (AdjoinRoot ((X : Poly K)^k))
      exact Finite.of_equiv _ (AdjoinRoot.powerBasisAux' (monic_X_pow k)).equivFun.toEquiv.symm
    letI : Fintype (ClassResidue k) := Fintype.ofFinite _
    letI : Fintype (ClassResidue k)ˣ := Fintype.ofFinite _
    have hrel : 3 * Fintype.card (ClassResidue k)ˣ = 2 * Fintype.card (ClassResidue k) := by
      simpa only [Nat.card_eq_fintype_card] using
        (truncated_card_three_mul_units (k := k) (Nat.pos_of_ne_zero hk0))
    have hc : Fintype.card (ClassResidue k) = 3^k := by
      simpa only [Nat.card_eq_fintype_card] using truncated_card k
    have hbound : Fintype.card (ClassResidue k)ˣ ≤ 3^k := by omega
    have hp := r356_missing_pair_lt_half k n _ _ (spare_degrees hn hk hw) hw
      (holes_fraction k (n-1) input (by omega) hbound)
      (holes_fraction k n input (by omega) hbound)
    have hU : (0 : ℝ) < Fintype.card (ClassResidue k)ˣ := by
      exact_mod_cast (Fintype.card_pos (α := (ClassResidue k)ˣ))
    rw [← add_div, div_lt_iff₀ hU] at hp
    have hnat : 2 * (holes k (n-1) + holes k n) < Fintype.card (ClassResidue k)ˣ := by
      exact_mod_cast (show (2:ℝ)*((holes k (n-1):ℝ)+(holes k n:ℝ)) <
        Fintype.card (ClassResidue k)ˣ by linarith)
    obtain ⟨x,hx,hy⟩ := unit_support_pair (residuePrimeCount k (n-1)) (residuePrimeCount k n)
      (classResidue k A) hrel (by simpa only [holes] using hnat)
    apply exists_of_classPairCount (by omega)
    exact classPairCount_pos_of_residue hx hy

theorem we_of_character_input (input : CharacterInput) : WE K := by
  intro n k hn hk hw A
  exact class_exists_of_character_input_at n k hn hk hw ⟨input.1 k, input.2⟩ A

end
end BinaryPrimeSums.Ternary
#print axioms BinaryPrimeSums.Ternary.class_exists_of_character_input_at
#print axioms BinaryPrimeSums.Ternary.we_of_character_input
