/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.Core.RootRadius

@[expose] public section

open scoped BigOperators Classical

namespace BinaryPrimeSums

private theorem list_sum_map_eq_sum_count (xs : List ℂ) (f : ℂ → ℂ)
    (s : Finset ℂ) (hs : ∀ z ∈ xs, z ∈ s) :
    (xs.map f).sum = ∑ z ∈ s, (xs.count z : ℂ) * f z := by
  classical
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hs x (by simp)
    have hxs : ∀ z ∈ xs, z ∈ s := fun z hz => hs z (List.mem_cons_of_mem _ hz)
    have hsingle : (∑ z ∈ s, if z = x then f z else 0) = f x := by
      rw [Finset.sum_eq_single x (fun z _ hz => ite_eq_right hz)
        (fun h => (h hx).elim), ite_eq_left rfl]
    rw [List.map_cons, List.sum_cons, ih hxs, ← hsingle, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : z = x
    · subst z
      simp [List.count_cons, Nat.cast_add] <;> ring
    · simp [List.count_cons, h, Ne.symm h]

/-- Bounds at sufficiently large even exponents suffice for the whole root list. -/
theorem norm_le_of_even_eventual_list_power_sum_bound (roots : List ℂ)
    {R : ℝ} (hR : 0 < R) {C : ℝ} {N : ℕ}
    (h : ∀ n ≥ N, ‖(roots.map (fun z => z ^ (2 * n))).sum‖ ≤ C * R ^ (2 * n))
    {a : ℂ} (ha : a ∈ roots) : ‖a‖ ≤ R := by
  classical
  let squares := roots.map (fun z => z ^ 2)
  have ha' : a ^ 2 ∈ squares := List.mem_map.mpr ⟨a, ha, rfl⟩
  have hpow (n : ℕ) : (squares.map (fun z => z ^ n)).sum =
      (roots.map (fun z => z ^ (2 * n))).sum := by
    simp [squares, List.map_map, Function.comp_def, pow_mul]
  have hsq := norm_le_of_list_power_sum_bound squares (pow_pos hR 2)
    (C := C) (N := N) (fun n hn => by
      rw [← list_sum_map_eq_sum_count squares (fun z => z ^ n) squares.toFinset
        (fun z hz => List.mem_toFinset.mpr hz), hpow n, ← pow_mul]
      exact h n hn) ha'
  rw [norm_pow] at hsq
  nlinarith [norm_nonneg a]

end BinaryPrimeSums

#print axioms BinaryPrimeSums.norm_le_of_even_eventual_list_power_sum_bound
