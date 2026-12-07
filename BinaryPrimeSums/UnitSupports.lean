/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

namespace BinaryPrimeSums.Ternary

/-- Too few absent unit classes force an additive pair in every class. -/
theorem unit_support_pair {R : Type*} [CommRing R] [Fintype R] [Fintype Rˣ]
    (c d : R → ℕ) (a : R)
    (hsize : 3 * Fintype.card Rˣ = 2 * Fintype.card R)
    (hmiss : 2 * ((Finset.univ.filter (fun u : Rˣ => c u = 0)).card +
      (Finset.univ.filter (fun u : Rˣ => d u = 0)).card) < Fintype.card Rˣ) :
    ∃ x : R, 0 < c x ∧ 0 < d (a - x) := by
  classical
  let S := Finset.univ.filter (fun u : Rˣ => c u ≠ 0)
  let T := Finset.univ.filter (fun u : Rˣ => d u ≠ 0)
  have hs : S.card + (Finset.univ.filter (fun u : Rˣ => c u = 0)).card =
      Fintype.card Rˣ := by
    simpa [S] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Rˣ))
      (p := fun u => c u ≠ 0)
  have ht : T.card + (Finset.univ.filter (fun u : Rˣ => d u = 0)).card =
      Fintype.card Rˣ := by
    simpa [T] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Rˣ))
      (p := fun u => d u ≠ 0)
  let f : Rˣ → R := fun u => a - (u : R)
  have hf : Function.Injective f := fun _ _ h => Units.ext (sub_right_inj.mp h)
  let S' := S.image (fun u : Rˣ => (u : R))
  let T' := T.image f
  have hs' : S'.card = S.card := Finset.card_image_of_injective _ Units.val_injective
  have ht' : T'.card = T.card := Finset.card_image_of_injective _ hf
  by_contra! h
  have hd : Disjoint S' T' := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hy
    have hcv : c u ≠ 0 := (Finset.mem_filter.mp hu).2
    have hdv : d v ≠ 0 := (Finset.mem_filter.mp hv).2
    have he' : a - (u : R) = v := by
      change a - (v : R) = u at he
      rw [← he]
      abel
    have hz := h u (Nat.pos_of_ne_zero hcv)
    rw [he'] at hz
    omega
  have hle := Finset.card_le_univ (S' ∪ T')
  rw [Finset.card_union_of_disjoint hd, hs', ht'] at hle
  omega

end BinaryPrimeSums.Ternary

#print axioms BinaryPrimeSums.Ternary.unit_support_pair
