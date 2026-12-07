/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.GeomLabelPartition
public import BinaryPrimeSums.LangTruncated

@[expose] public section

open Polynomial

namespace BinaryPrimeSums.LangTorsor

noncomputable section

private theorem truncatedFrobenius_mk (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E]
    (k : ℕ) (P : E[X]) :
    truncatedFrobenius K E k (AdjoinRoot.mk ((X : E[X]) ^ k) P) =
      AdjoinRoot.mk ((X : E[X]) ^ k) (P.map (FiniteField.frobeniusAlgHom K E).toRingHom) := by
  let φ := (FiniteField.frobeniusAlgHom K E).toRingHom
  let π := AdjoinRoot.mk ((X : E[X]) ^ k)
  have hmap : (truncatedFrobenius K E k).comp π = π.comp (Polynomial.mapRingHom φ) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [π, φ, truncatedFrobenius, AdjoinRoot.mk_C, RingHom.comp_apply]
    · simp [π, φ, truncatedFrobenius, AdjoinRoot.mk_X, RingHom.comp_apply]
  exact DFunLike.congr_fun hmap P

/-- Iterating `truncatedFrobenius` `n` times on `AdjoinRoot.mk (X ^ k) P` maps the coefficients
of `P` by `iterFrob K E n`. -/
theorem frobeniusOrbit_truncated_eq_map
    (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E]
    (k n : ℕ) (P : E[X]) :
    frobeniusOrbit (truncatedFrobenius K E k) (AdjoinRoot.mk ((X : E[X]) ^ k) P) n =
      AdjoinRoot.mk ((X : E[X]) ^ k) (P.map (iterFrob K E n)) := by
  induction n with
  | zero =>
    change AdjoinRoot.mk ((X : E[X]) ^ k) P =
      AdjoinRoot.mk ((X : E[X]) ^ k) (P.map (RingHom.id E))
    rw [Polynomial.map_id]
  | succ n ih =>
    rw [frobeniusOrbit, ih, truncatedFrobenius_mk, Polynomial.map_map]
    have hcomp :
        (FiniteField.frobeniusAlgHom K E).toRingHom.comp (iterFrob K E n) =
          iterFrob K E (n + 1) := by
      apply RingHom.ext
      intro x
      rw [RingHom.comp_apply, iterFrob_apply, iterFrob_apply]
      change (x ^ (Fintype.card K ^ n)) ^ Fintype.card K = x ^ (Fintype.card K ^ (n + 1))
      rw [← pow_mul, pow_succ]
    rw [hcomp]

#print axioms frobeniusOrbit_truncated_eq_map

end
end BinaryPrimeSums.LangTorsor
