/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

/-- The coefficient Frobenius orbit, with the polynomial variable held fixed
when the endomorphism is induced by a map of coefficient rings. -/
def frobeniusOrbit {A : Type*} [CommRing A] (F : A →+* A) (x : A) : ℕ → A
  | 0 => x
  | i + 1 => F (frobeniusOrbit F x i)

theorem frobeniusOrbit_mul {A : Type*} [CommRing A] (F : A →+* A) (x y : A)
    (i : ℕ) :
    frobeniusOrbit F (x * y) i =
      frobeniusOrbit F x i * frobeniusOrbit F y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [frobeniusOrbit, ih, map_mul]

theorem frobeniusOrbit_endomorphism {A : Type*} [CommRing A]
    (F : A →+* A) (x : A) (i : ℕ) :
    frobeniusOrbit F (F x) i = frobeniusOrbit F x (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact congrArg F ih

/-- Iterate the Lang equation and telescope the multipliers. -/
theorem frobeniusOrbit_of_lang {A : Type*} [CommRing A]
    (F : A →+* A) (g z : A) (h : F z = g * z) (r : ℕ) :
    frobeniusOrbit F z r = (∏ i ∈ Finset.range r, frobeniusOrbit F g i) * z := by
  induction r with
  | zero => simp [frobeniusOrbit]
  | succ r ih =>
    rw [← frobeniusOrbit_endomorphism, h, frobeniusOrbit_mul, ih,
      Finset.prod_range_succ]
    ac_rfl

/-- The product of conjugate linear factors in a ring receiving the polynomial
ring. In the application, `π` is the quotient modulo `X ^ k`. -/
theorem lang_frobenius_product {E A : Type*} [CommRing E] [CommRing A]
    (q : ℕ) (F : A →+* A) (π : E[X] →+* A)
    (hX : F (π X) = π X)
    (hC : ∀ a : E, F (π (C a)) = π (C (a ^ q)))
    (a : E) (z : A) (h : F z = π (X - C a) * z) (r : ℕ) :
    frobeniusOrbit F z r =
      π (∏ i ∈ Finset.range r, (X - C (a ^ (q ^ i)))) * z := by
  have horbit (i : ℕ) :
      frobeniusOrbit F (π (X - C a)) i = π (X - C (a ^ (q ^ i))) := by
    induction i with
    | zero => simp [frobeniusOrbit]
    | succ i ih =>
      rw [frobeniusOrbit, ih, map_sub, map_sub, hX, hC, pow_succ q i, pow_mul, ← map_sub]
  rw [frobeniusOrbit_of_lang F _ z h, map_prod]
  simp only [horbit]

/-- If the Frobenius product is the image of the monic irreducible polynomial
of the base point, Frobenius iteration on this fiber is multiplication
by that image. Here Frobenius means the power map on the point coordinates. -/
theorem lang_frobenius_of_factorization {K E A : Type*}
    [CommRing K] [CommRing E] [CommRing A]
    (ι : K →+* E) (q r : ℕ) (F : A →+* A) (π : E[X] →+* A)
    (hX : F (π X) = π X)
    (hC : ∀ a : E, F (π (C a)) = π (C (a ^ q)))
    (a : E) (z : A) (h : F z = π (X - C a) * z)
    (P : K[X]) (hP : P.map ι = ∏ i ∈ Finset.range r, (X - C (a ^ (q ^ i)))) :
    frobeniusOrbit F z r = π (P.map ι) * z := by
  rw [hP]
  exact lang_frobenius_product q F π hX hC a z h r

#print axioms frobeniusOrbit_of_lang
#print axioms lang_frobenius_product
#print axioms lang_frobenius_of_factorization

end BinaryPrimeSums.LangTorsor
