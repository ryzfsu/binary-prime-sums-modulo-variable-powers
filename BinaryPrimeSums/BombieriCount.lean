/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor.Bombieri

theorem count_budget (W S : ℕ) (hS : 2 * W + 5 ≤ S)
    (ell : ℕ → ℕ) (hell : ∀ d, d - W ≤ ell d ∧ ell d ≤ d + 1) :
    let A := S - 1
    let B := S + 3 * W + 3
    ell (S * A + B) < ell A * ell B := by
  dsimp only
  have h1 : 1 ≤ S := by omega
  have hwA : W ≤ S - 1 := by omega
  have hwB : W ≤ S + 3 * W + 3 := by omega
  have hprod := Nat.mul_le_mul (hell (S - 1)).1 (hell (S + 3 * W + 3)).1
  refine lt_of_le_of_lt (hell _).2 (lt_of_lt_of_le ?_ hprod)
  have hi : (2 : ℤ) * W + 5 ≤ (S : ℤ) := by exact_mod_cast hS
  zify [h1, hwA, hwB]
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ (W : ℤ) + 2 by positivity)
    (show 0 ≤ (S : ℤ) - (2 * W + 5) by omega)]

theorem auxiliary_vanishes {K O F ι : Type*} [Field K] [CommRing O] [Algebra K O]
    [Field F] [Algebra K F] (P : O →ₐ[K] F)
    (s : Finset ι) (c : ι → K) (f g twistG : ι → O) (S : ℕ)
    (Fr : F →+* F) (hFr : ∀ x, Fr x = x ^ S)
    (hfixed : ∀ a : K, Fr (algebraMap K F a) = algebraMap K F a)
    (htwist : ∀ i ∈ s, (P (g i)) ^ (S ^ 2) = P (twistG i))
    (hzero : ∑ i ∈ s, c i • (f i ^ S * twistG i) = 0) :
    P (∑ i ∈ s, c i • (f i * g i ^ S)) = 0 := by
  have h := congrArg P hzero
  simp only [map_sum, map_zero, map_smul, map_mul, map_pow] at h ⊢
  have hsum : Fr (∑ i ∈ s, c i • (P (f i) * P (g i) ^ S)) = 0 := by
    rw [map_sum, ← h]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Algebra.smul_def, map_mul, hfixed, map_mul, map_pow]
    rw [hFr (P (f i)), hFr (P (g i)), ← pow_mul, ← pow_two, htwist i hi]
    exact (Algebra.smul_def _ _).symm
  exact Fr.injective (hsum.trans (map_zero Fr).symm)

theorem count_complement {H : Type*} [Fintype H] (s : H → ℝ) (D : ℝ)
    (hD : 0 ≤ D) (hsum : ∑ h, s h = 0) (hub : ∀ h, s h ≤ D)
    (h : H) : |s h| ≤ (Fintype.card H : ℝ) * D := by
  classical
  have hcard : (1 : ℝ) ≤ Fintype.card H := by
    letI : Nonempty H := ⟨h⟩
    exact_mod_cast Fintype.card_pos (α := H)
  have hsplit : s h + ∑ t ∈ Finset.univ.erase h, s t = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ h), hsum]
  have hlower : -s h ≤ (Fintype.card H : ℝ) * D := by
    calc
      -s h = ∑ t ∈ Finset.univ.erase h, s t := by linarith
      _ ≤ ∑ _t ∈ Finset.univ.erase h, D := Finset.sum_le_sum fun t _ => hub t
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by
          exact_mod_cast Finset.card_le_univ (Finset.univ.erase h)) hD
  have hupper := (hub h).trans (le_mul_of_one_le_left hD hcard)
  exact abs_le.mpr ⟨by linarith, hupper⟩

theorem centered_character_sum {H : Type*} [Fintype H]
    (χ : H → ℂ) (s : H → ℝ) (avg D : ℝ) (hχ : ∑ h, χ h = 0)
    (hχnorm : ∀ h, ‖χ h‖ ≤ 1) (hs : ∀ h, |s h - avg| ≤ D) :
    ‖∑ h, χ h * (s h : ℂ)‖ ≤ (Fintype.card H : ℝ) * D := by
  have heq : (∑ h, χ h * (s h : ℂ)) =
      ∑ h, χ h * ((s h - avg : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hχ, zero_mul, sub_zero]
  rw [heq]
  calc
    _ ≤ ∑ h, ‖χ h * ((s h - avg : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _h : H, D := by
      apply Finset.sum_le_sum
      intro h _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχnorm h)).trans (hs h)
    _ = _ := by simp [nsmul_eq_mul]

/-- Fibre counts with a scaled upper bound give a square-root estimate after centering. -/
theorem moment_bound_of_scaled_counts {H : Type*} [Fintype H]
    (χ : H → ℂ) (counts : H → ℕ) (W S : ℕ) (hS : 1 ≤ S)
    (hN : 0 < Fintype.card H)
    (hcounts : ∑ h, counts h = S ^ 2 - 1)
    (hub : ∀ h, Fintype.card H * counts h ≤ (S - 1) + S * (S + 3 * W + 3))
    (hχ : ∑ h, χ h = 0) (hχnorm : ∀ h, ‖χ h‖ ≤ 1) :
    ‖∑ h, χ h * (counts h : ℂ)‖ ≤
      (Fintype.card H : ℝ) * (3 * (W : ℝ) + 4) * (S : ℝ) := by
  let N : ℝ := Fintype.card H
  let Q : ℝ := (S : ℝ) ^ 2 - 1
  let D : ℝ := (3 * (W : ℝ) + 4) * (S : ℝ)
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast hN
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hNatSub : 1 ≤ S ^ 2 := by nlinarith [Nat.mul_le_mul hS hS]
  have htotal : ∑ h, (counts h : ℝ) = Q := by
    have heq := congrArg (fun n : ℕ => (n : ℝ)) hcounts
    simpa only [Q, Nat.cast_sum, Nat.cast_sub hNatSub, Nat.cast_pow, Nat.cast_one] using heq
  have hzero : ∑ h, (N * (counts h : ℝ) - Q) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htotal]
    simp [N, nsmul_eq_mul]
  have hdeviation (h : H) : N * (counts h : ℝ) - Q ≤ D := by
    have hcast : (Fintype.card H : ℝ) * (counts h : ℝ) ≤
        (S : ℝ) - 1 + (S : ℝ) * ((S : ℝ) + 3 * (W : ℝ) + 3) := by
      have he := (Nat.cast_le (α := ℝ)).mpr (hub h)
      push_cast [Nat.cast_sub hS] at he
      exact he
    dsimp [D, Q, N]
    nlinarith
  have hs (h : H) : |(counts h : ℝ) - Q / N| ≤ D := by
    have hb := count_complement (fun h => N * (counts h : ℝ) - Q) D hD hzero hdeviation h
    have heq : N * ((counts h : ℝ) - Q / N) = N * (counts h : ℝ) - Q := by
      field_simp
    rw [← heq, abs_mul, abs_of_pos hNpos] at hb
    exact le_of_mul_le_mul_left hb hNpos
  simpa only [D, ← mul_assoc, Complex.ofReal_natCast] using
    centered_character_sum χ (fun h => (counts h : ℝ)) (Q / N) D hχ hχnorm hs

#print axioms count_budget
#print axioms auxiliary_vanishes
#print axioms count_complement
#print axioms centered_character_sum
#print axioms moment_bound_of_scaled_counts

end BinaryPrimeSums.LangTorsor.Bombieri
