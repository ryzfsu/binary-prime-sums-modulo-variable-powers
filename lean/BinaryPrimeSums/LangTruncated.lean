/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangFrobenius

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

/-- Coefficient Frobenius on the truncated polynomial ring, fixing the class of X. -/
noncomputable def truncatedFrobenius
    (K E : Type*) [Field K] [Fintype K] [CommRing E] [Algebra K E] (k : ℕ) :
    AdjoinRoot ((X : E[X]) ^ k) →+* AdjoinRoot ((X : E[X]) ^ k) :=
  AdjoinRoot.map (FiniteField.frobeniusAlgHom K E).toRingHom (X ^ k) (X ^ k)
    (by simp)

theorem truncated_lang_frobenius_product
    (K E : Type*) [Field K] [Fintype K] [CommRing E] [Algebra K E]
    (k r : ℕ) (a : E) (z : AdjoinRoot ((X : E[X]) ^ k))
    (h : truncatedFrobenius K E k z = AdjoinRoot.mk (X ^ k) (X - C a) * z) :
    frobeniusOrbit (truncatedFrobenius K E k) z r =
      AdjoinRoot.mk (X ^ k)
        (∏ i ∈ Finset.range r, (X - C (a ^ (Fintype.card K ^ i)))) * z := by
  apply lang_frobenius_product (Fintype.card K)
    (truncatedFrobenius K E k) (AdjoinRoot.mk (X ^ k)) _ _ a z h r
  · simp [truncatedFrobenius, AdjoinRoot.mk_X]
  · intro b
    simp only [truncatedFrobenius, AdjoinRoot.mk_C]
    change AdjoinRoot.map (FiniteField.frobeniusAlgHom K E).toRingHom
      (X ^ k) (X ^ k) _ (AdjoinRoot.of (X ^ k) b) =
      AdjoinRoot.of (X ^ k) (b ^ Fintype.card K)
    rw [AdjoinRoot.map_of]
    rfl

#print axioms truncated_lang_frobenius_product

end BinaryPrimeSums.LangTorsor
