/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.TowerFiber
public import BinaryPrimeSums.SplitFrobenius

@[expose] public section

open Polynomial

namespace BinaryPrimeSums.LangTorsor

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]

theorem point_base_frobenius (q : ℕ) (hq : 2 ≤ q) (m r : ℕ) (u : E)
    (P : LangTower K q hq m →+* E)
    (hP : P.comp (langTowerBaseMap K q hq m) = eval₂RingHom (algebraMap K E) u)
    (hu : u ^ (Fintype.card K ^ r) = u) (g : K[X]) :
    P (langTowerBaseMap K q hq m g) ^ (Fintype.card K ^ r) =
      P (langTowerBaseMap K q hq m g) := by
  let φ := FiniteField.frobeniusAlgHom K E
  have hF (x : E) (n : ℕ) : ((φ.toRingHom ^ n) x) = x ^ (Fintype.card K ^ n) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      change (φ.toRingHom ^ n) (φ x) = _
      rw [ih]
      change (x ^ Fintype.card K) ^ (Fintype.card K ^ n) = _
      rw [← pow_mul, pow_succ']
  have hcomp : (φ.toRingHom ^ r).comp (eval₂RingHom (algebraMap K E) u) =
      eval₂RingHom (algebraMap K E) u := by
    apply Polynomial.ringHom_ext
    · intro a
      change (φ.toRingHom ^ r) (eval₂ (algebraMap K E) u (C a)) = eval₂ (algebraMap K E) u (C a)
      rw [eval₂_C]
      clear hu
      induction r with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ]
        change (φ.toRingHom ^ n) (φ (algebraMap K E a)) = _
        exact (congrArg (φ.toRingHom ^ n) (φ.commutes a)).trans ih
    · change (φ.toRingHom ^ r) (eval₂ (algebraMap K E) u X) = eval₂ (algebraMap K E) u X
      rw [eval₂_X]
      simpa only [hF] using hu
  have hg := DFunLike.congr_fun hP g
  rw [RingHom.comp_apply] at hg
  rw [hg, ← hF]
  exact DFunLike.congr_fun hcomp g

theorem point_tame_frobenius (q : ℕ) (hq : 2 ≤ q) (m r : ℕ) (u : E)
    (hqK : q = Fintype.card K) (P : LangTower K q hq m →+* E)
    (hP : P.comp (langTowerBaseMap K q hq m) = eval₂RingHom (algebraMap K E) u) :
    P (langStage K q hq m).eta ^ (Fintype.card K ^ r) =
      (∏ i ∈ Finset.range r, -(u ^ (Fintype.card K ^ i))) * P (langStage K q hq m).eta := by
  have hu : P (langStage K q hq m).u = u := by
    rw [← langTowerBaseMap_X]
    have he := DFunLike.congr_fun hP X
    change P (langTowerBaseMap K q hq m X) = eval₂ (algebraMap K E) u X at he
    rw [eval₂_X] at he
    exact he
  have hη := congrArg P (langStage_eta_pow K q hq m)
  simp only [map_pow, map_neg, hu] at hη
  apply tame_frobenius_product
  let eta := P (langStage K q hq m).eta
  change eta ^ Fintype.card K = -u * eta
  calc
    eta ^ Fintype.card K = eta ^ (q - 1 + 1) := by congr 1; omega
    _ = -u * eta := by rw [pow_succ, show eta ^ (q - 1) = -u from hη]

#print axioms point_base_frobenius
#print axioms point_tame_frobenius

end BinaryPrimeSums.LangTorsor
