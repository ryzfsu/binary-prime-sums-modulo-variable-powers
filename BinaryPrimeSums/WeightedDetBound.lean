/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-!
# WeightedDetBound (R5-D1)

Uniform weighted determinant degree bound for polynomial matrices `M : Matrix ι ι K[X]`
whose entries satisfy the Artin-Schreier-Witt filtration inequality
  `M i j ≠ 0 → N * (M i j).natDegree + wt i ≤ W + wt j`,
where `N = Fintype.card ι > 0`.

Covers `N = 3` (`W_1`), `N = 9` (`W_2`), and `N = 27` (`W_3`) in a single theorem,
without invoking algebraic valuations at infinity. Also proves determinant nonvanishing
from `mulVec`-injectivity over any integral domain (via `FractionRing`).
-/

@[expose] public section

namespace BinaryPrimeSums.WittTower

open Polynomial
open scoped BigOperators

section PolyHelpers

variable {R : Type*} [CommRing R]

theorem natDegree_finset_sum_le_of_le {α : Type*} (s : Finset α) (f : α → R[X]) (B : ℕ)
    (h : ∀ a ∈ s, (f a).natDegree ≤ B) :
    (∑ a ∈ s, f a).natDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih (fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem natDegree_finset_prod_le_sum {α : Type*} (s : Finset α) (f : α → R[X]) :
    (∏ a ∈ s, f a).natDegree ≤ ∑ a ∈ s, (f a).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (natDegree_mul_le).trans (Nat.add_le_add_left ih _)

theorem natDegree_units_zsmul_le (u : ℤˣ) (p : R[X]) :
    (u • p).natDegree ≤ p.natDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [natDegree_neg]

end PolyHelpers

section WeightedDet

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generic weighted determinant degree bound:
if `Fintype.card ι = N > 0` and every nonzero entry of `M : Matrix ι ι R[X]` satisfies
`N * deg(M i j) + wt i ≤ W + wt j`, then `deg(det M) ≤ W`. -/
theorem weighted_det_natDegree_le (N : ℕ) (hN : 0 < N) (hcard : Fintype.card ι = N)
    (wt : ι → ℕ) (W : ℕ) (M : Matrix ι ι R[X])
    (hM : ∀ i j : ι, M i j ≠ 0 → N * (M i j).natDegree + wt i ≤ W + wt j) :
    M.det.natDegree ≤ W := by
  rw [Matrix.det_apply]
  refine natDegree_finset_sum_le_of_le Finset.univ _ W fun σ _ => ?_
  refine (natDegree_units_zsmul_le (Equiv.Perm.sign σ) _).trans ?_
  by_cases hzero : ∃ i : ι, M (σ i) i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hprod0 : ∏ i : ι, M (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
    rw [hprod0, natDegree_zero]
    exact Nat.zero_le W
  · push Not at hzero
    refine (natDegree_finset_prod_le_sum Finset.univ (fun i => M (σ i) i)).trans ?_
    have hsum_le :
        ∑ i : ι, (N * (M (σ i) i).natDegree + wt (σ i)) ≤ ∑ i : ι, (W + wt i) :=
      Finset.sum_le_sum fun i _ => hM (σ i) i (hzero i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hsum_le
    have hwt_eq : ∑ i : ι, wt (σ i) = ∑ i : ι, wt i :=
      Equiv.sum_comp σ wt
    rw [hwt_eq] at hsum_le
    have hmul_le : N * (∑ i : ι, (M (σ i) i).natDegree) ≤ N * W :=
      Nat.le_of_add_le_add_right hsum_le
    exact Nat.le_of_mul_le_mul_left hmul_le hN

/-- Specialization to `W_1` (`N = 3`, `ι = Fin 3`). -/
theorem weighted_det_natDegree_le_3 (d0 W : ℕ) (M : Matrix (Fin 3) (Fin 3) R[X])
    (hM : ∀ i j : Fin 3, M i j ≠ 0 → 3 * (M i j).natDegree + d0 * i.val ≤ W + d0 * j.val) :
    M.det.natDegree ≤ W :=
  weighted_det_natDegree_le 3 (by omega) (by simp) (fun i : Fin 3 => d0 * i.val) W M hM

/-- Specialization to `W_2` (`N = 9`, `ι = Fin 3 × Fin 3`). -/
theorem weighted_det_natDegree_le_9 (d0 j1 W : ℕ)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) R[X])
    (hM : ∀ i j : Fin 3 × Fin 3, M i j ≠ 0 →
      9 * (M i j).natDegree + (3 * d0 * i.1.val + j1 * i.2.val) ≤
        W + (3 * d0 * j.1.val + j1 * j.2.val)) :
    M.det.natDegree ≤ W :=
  weighted_det_natDegree_le 9 (by omega) (by simp)
    (fun i : Fin 3 × Fin 3 => 3 * d0 * i.1.val + j1 * i.2.val) W M hM

/-- Specialization to `W_3` (`N = 27`, `ι = Fin 3 × Fin 3 × Fin 3`). -/
theorem weighted_det_natDegree_le_27 (d0 j1 j2 W : ℕ)
    (M : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) R[X])
    (hM : ∀ i j : Fin 3 × Fin 3 × Fin 3, M i j ≠ 0 →
      27 * (M i j).natDegree + (9 * d0 * i.1.val + 3 * j1 * i.2.1.val + j2 * i.2.2.val) ≤
        W + (9 * d0 * j.1.val + 3 * j1 * j.2.1.val + j2 * j.2.2.val)) :
    M.det.natDegree ≤ W :=
  weighted_det_natDegree_le 27 (by omega) (by simp)
    (fun i : Fin 3 × Fin 3 × Fin 3 => 9 * d0 * i.1.val + 3 * j1 * i.2.1.val + j2 * i.2.2.val)
    W M hM

end WeightedDet

section DetNonzero

variable {D : Type*} [CommRing D] [IsDomain D]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over an integral domain `D`, if `M.mulVec` is injective on `ι → D` then `M.det ≠ 0`. -/
theorem det_ne_zero_of_mulVec_injective (M : Matrix ι ι D)
    (hinj : ∀ v : ι → D, M.mulVec v = 0 → v = 0) :
    M.det ≠ 0 := by
  classical
  let L := FractionRing D
  let f : D →+* L := algebraMap D L
  have hfinj : Function.Injective f := IsFractionRing.injective D L
  intro hdet0
  have hdetL : (M.map f).det = 0 := by
    calc
      (M.map f).det = f M.det := (RingHom.map_det f M).symm
      _ = 0 := by rw [hdet0, map_zero]
  obtain ⟨v, hvne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetL
  -- Clear denominators of the finite tuple `v : ι → L`
  have hrep : ∀ i : ι, ∃ a : D, ∃ s : nonZeroDivisors D, f a = v i * f (s : D) := fun i => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors D) (v i)
    exact ⟨a, s, h.symm⟩
  choose a s hs using hrep
  let S : D := ∏ i : ι, (s i : D)
  have hS_ne : S ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact nonZeroDivisors.ne_zero (s i).2
  let w : ι → D := fun i => a i * ∏ j ∈ Finset.univ.erase i, (s j : D)
  have hfw : ∀ i : ι, f (w i) = f S * v i := fun i => by
    have hS_split : S = (s i : D) * ∏ j ∈ Finset.univ.erase i, (s j : D) :=
      (Finset.mul_prod_erase Finset.univ (fun j => (s j : D)) (Finset.mem_univ i)).symm
    calc
      f (w i) = f (a i) * f (∏ j ∈ Finset.univ.erase i, (s j : D)) := map_mul f _ _
      _ = (v i * f (s i : D)) * f (∏ j ∈ Finset.univ.erase i, (s j : D)) := by rw [hs i]
      _ = (f (s i : D) * f (∏ j ∈ Finset.univ.erase i, (s j : D))) * v i := by ring
      _ = f S * v i := by rw [← map_mul, ← hS_split]
  have hMw : M.mulVec w = 0 := by
    funext i
    apply hfinj
    change f (M.mulVec w i) = f 0
    rw [map_zero]
    have hcalc : f (M.mulVec w i) = f S * ((M.map f).mulVec v i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hfw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hcalc, hMv, Pi.zero_apply, mul_zero]
  have hw0 : w = 0 := hinj w hMw
  apply hvne
  funext i
  have hwi : f S * v i = 0 := by
    rw [← hfw i, hw0, Pi.zero_apply, map_zero]
  have hfS_ne : f S ≠ 0 := by
    intro h0
    exact hS_ne (hfinj (by rw [h0, map_zero]))
  exact (mul_eq_zero.mp hwi).resolve_left hfS_ne

end DetNonzero

#print axioms weighted_det_natDegree_le
#print axioms weighted_det_natDegree_le_3
#print axioms weighted_det_natDegree_le_9
#print axioms weighted_det_natDegree_le_27
#print axioms det_ne_zero_of_mulVec_injective

end BinaryPrimeSums.WittTower
