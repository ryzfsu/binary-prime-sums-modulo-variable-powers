/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

namespace BinaryPrimeSums.LangTorsor

open Module Polynomial

universe u

noncomputable def stepPoly {R : Type*} [CommRing R] (d : ℕ) (c a : R) : R[X] :=
  X ^ d - C c * X - C a

private theorem tail_natDegree_lt {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (hd : 1 ≤ d)
    {c a : R} (hc : c = 0 ∨ 2 ≤ d) (hzero : C c * X + C a ≠ 0) :
    (C c * X + C a).natDegree < d := by
  rcases hc with rfl | hd2
  · simp only [map_zero, zero_mul, zero_add, natDegree_C]
    exact hd
  · refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (natDegree_C_mul_le c X).trans_lt (by rw [natDegree_X]; omega)
    · rw [natDegree_C]; omega

theorem stepPoly_monic {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (hd : 1 ≤ d)
    {c a : R} (hc : c = 0 ∨ 2 ≤ d) :
    (stepPoly d c a).Monic := by
  unfold stepPoly
  rw [sub_sub]
  by_cases hzero : C c * X + C a = 0
  · rw [hzero, sub_zero]
    exact monic_X_pow d
  · exact monic_X_pow_sub ((natDegree_lt_iff_degree_lt hzero).mp (tail_natDegree_lt hd hc hzero))

theorem stepPoly_natDegree {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (hd : 1 ≤ d)
    {c a : R} (hc : c = 0 ∨ 2 ≤ d) :
    (stepPoly d c a).natDegree = d := by
  unfold stepPoly
  rw [sub_sub]
  by_cases hzero : C c * X + C a = 0
  · rw [hzero, sub_zero, natDegree_X_pow]
  · have hlt : (C c * X + C a).natDegree < (X ^ d : R[X]).natDegree := by
      rw [natDegree_X_pow]
      exact tail_natDegree_lt hd hc hzero
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

structure LangStage (F : Type u) [Field F] (q : ℕ) where
  Ring : Type u
  commRing : CommRing Ring
  nontrivial : Nontrivial Ring
  u : Ring
  eta : Ring
  prev : Ring

attribute [instance] LangStage.commRing LangStage.nontrivial

theorem nontrivial_adjoinRoot_step {R : Type*} [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 1 ≤ d) {c a : R} (hc : c = 0 ∨ 2 ≤ d) :
    Nontrivial (AdjoinRoot (stepPoly d c a)) := by
  let P := stepPoly d c a
  have hP : P.Monic := stepPoly_monic hd hc
  have hdeg : P.natDegree = d := stepPoly_natDegree hd hc
  let pb := AdjoinRoot.powerBasis' hP
  have hdim : 0 < pb.dim := by change 0 < P.natDegree; omega
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have hr := congrArg (fun x => pb.basis.repr x ⟨0, hdim⟩) h
  have h1 : (1 : AdjoinRoot P) = pb.basis ⟨0, hdim⟩ := by
    rw [pb.basis_eq_pow]
    simp
  rw [h1, pb.basis.repr_self, map_zero] at hr
  simp at hr

/-- Recursive construction of the `q`-Lang tower `F[u, η, w₁, ..., w_s]` (`s` Artin–Schreier stages). -/
noncomputable def langStage (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q) : ℕ → LangStage F q
  | 0 =>
    let P : F[X][X] := stepPoly (q - 1) 0 (-Polynomial.X)
    letI : Nontrivial (AdjoinRoot P) := nontrivial_adjoinRoot_step (d := q - 1) (by omega) (Or.inl rfl)
    { Ring := AdjoinRoot P
      commRing := inferInstance
      nontrivial := inferInstance
      u := AdjoinRoot.of P Polynomial.X
      eta := AdjoinRoot.root P
      prev := 1 }
  | s + 1 =>
    let prevStage := langStage F q hq s
    letI : CommRing prevStage.Ring := prevStage.commRing
    letI : Nontrivial prevStage.Ring := prevStage.nontrivial
    let P : prevStage.Ring[X] := stepPoly q 1 (-prevStage.u * prevStage.prev)
    letI : Nontrivial (AdjoinRoot P) := nontrivial_adjoinRoot_step (d := q) (by omega) (Or.inr hq)
    { Ring := AdjoinRoot P
      commRing := inferInstance
      nontrivial := inferInstance
      u := AdjoinRoot.of P prevStage.u
      eta := AdjoinRoot.of P prevStage.eta
      prev := AdjoinRoot.root P }

/-- Carrier ring of the `m`-th stage of the `q`-Lang torsor tower. -/
abbrev LangTower (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q) (m : ℕ) : Type _ :=
  (langStage F q hq m).Ring

/-- Defining Kummer relation `η^(q - 1) = -u` at stage `s`. -/
theorem langStage_eta_pow (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q) (s : ℕ) :
    (langStage F q hq s).eta ^ (q - 1) = -(langStage F q hq s).u := by
  induction s with
  | zero =>
    change (AdjoinRoot.root (stepPoly (q - 1) 0 (-Polynomial.X : F[X]))) ^ (q - 1) =
      -(AdjoinRoot.of _ Polynomial.X)
    let P : F[X][X] := stepPoly (q - 1) 0 (-Polynomial.X)
    have heval : AdjoinRoot.mk P (stepPoly (q - 1) 0 (-Polynomial.X)) = 0 :=
      AdjoinRoot.mk_self
    simp only [stepPoly, map_sub, map_pow, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
      map_zero, zero_mul, sub_zero, map_neg] at heval
    exact sub_eq_zero.mp heval
  | succ s ih =>
    let prev := langStage F q hq s
    let P : prev.Ring[X] := stepPoly q 1 (-prev.u * prev.prev)
    change (AdjoinRoot.of P prev.eta) ^ (q - 1) = -(AdjoinRoot.of P prev.u)
    rw [← map_pow, ih, map_neg]

/-- Defining Artin–Schreier relation `w_{s+1}^q - w_{s+1} = -u * w_s` at stage `s + 1`. -/
theorem langStage_prev_eq (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q) (s : ℕ) :
    let prev := langStage F q hq s
    let P : prev.Ring[X] := stepPoly q 1 (-prev.u * prev.prev)
    (AdjoinRoot.root P) ^ q - AdjoinRoot.root P =
      -(AdjoinRoot.of P prev.u) * AdjoinRoot.of P prev.prev := by
  let prev := langStage F q hq s
  let P : prev.Ring[X] := stepPoly q 1 (-prev.u * prev.prev)
  have heval : AdjoinRoot.mk P (stepPoly q 1 (-prev.u * prev.prev)) = 0 :=
    AdjoinRoot.mk_self
  simp only [stepPoly, map_sub, map_pow, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    map_one, one_mul, map_neg] at heval
  exact sub_eq_zero.mp heval

variable (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q)

/-- The coefficient-ring map is the composite of the monic adjunction maps. -/
noncomputable def langTowerBaseMap :
    (m : ℕ) → F[X] →+* (langStage F q hq m).Ring
  | 0 => AdjoinRoot.of (stepPoly (q - 1) 0 (-Polynomial.X))
  | m + 1 =>
      let stage := langStage F q hq m
      let P : stage.Ring[X] := stepPoly q 1 (-stage.u * stage.prev)
      (AdjoinRoot.of P).comp (langTowerBaseMap m)

noncomputable instance langTowerAlgebra :
    (m : ℕ) → Algebra F[X] (langStage F q hq m).Ring
  | 0 => by
      change Algebra F[X] (AdjoinRoot (stepPoly (q - 1) 0 (-Polynomial.X : F[X])))
      infer_instance
  | m + 1 => by
      let t := langStage F q hq m
      let P : t.Ring[X] := stepPoly q 1 (-t.u * t.prev)
      letI : Algebra F[X] t.Ring := langTowerAlgebra m
      change Algebra F[X] (AdjoinRoot P)
      infer_instance

theorem langTower_algebraMap (m : ℕ) :
    algebraMap F[X] (LangTower F q hq m) = langTowerBaseMap F q hq m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      let t := langStage F q hq m
      let P : t.Ring[X] := stepPoly q 1 (-t.u * t.prev)
      change (AdjoinRoot.of P).comp (algebraMap F[X] t.Ring) =
        (AdjoinRoot.of P).comp (langTowerBaseMap F q hq m)
      rw [ih]

/-- The image of the coefficient indeterminate is the named base coordinate. -/
theorem langTowerBaseMap_X (m : ℕ) :
    langTowerBaseMap F q hq m Polynomial.X = (langStage F q hq m).u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let stage := langStage F q hq m
    let P : stage.Ring[X] := stepPoly q 1 (-stage.u * stage.prev)
    change AdjoinRoot.of P (langTowerBaseMap F q hq m Polynomial.X) = AdjoinRoot.of P stage.u
    rw [ih]



noncomputable def stepBasis {R : Type*} [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 1 ≤ d) (c a : R) (hc : c = 0 ∨ 2 ≤ d) :
    Basis (Fin d) R (AdjoinRoot (stepPoly d c a)) :=
  (AdjoinRoot.powerBasis' (stepPoly_monic hd hc)).basis.reindex
    (finCongr (stepPoly_natDegree hd hc))

theorem stepBasis_apply {R : Type*} [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 1 ≤ d) (c a : R) (hc : c = 0 ∨ 2 ≤ d) (i : Fin d) :
    stepBasis hd c a hc i = AdjoinRoot.root (stepPoly d c a) ^ (i : ℕ) := by
  rw [stepBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

abbrev TowerDigit (q m : ℕ) := Fin (q - 1) × (Fin m → Fin q)

def digitZero (q : ℕ) : Fin (q - 1) ≃ TowerDigit q 0 where
  toFun a := (a, Fin.elim0)
  invFun i := i.1
  left_inv _ := rfl
  right_inv i := Prod.ext rfl (Subsingleton.elim _ _)

/-- Wild digits are ordered from the latest root to the earliest root. -/
def towerDigitSucc (q m : ℕ) : TowerDigit q m × Fin q ≃ TowerDigit q (m + 1) where
  toFun i := (i.1.1, Fin.cons i.2 i.1.2)
  invFun i := ((i.1, fun j => i.2 j.succ), i.2 0)
  left_inv i := by simp
  right_inv i := by
    refine Prod.ext (by rfl) ?_
    change Fin.cons (i.2 0) (fun j => i.2 j.succ) = i.2
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp

noncomputable def langPiBasis :
    (m : ℕ) → Basis (TowerDigit q m) F[X] (LangTower F q hq m)
  | 0 => by
      change Basis (TowerDigit q 0) F[X] (AdjoinRoot (stepPoly (q - 1) 0 (-Polynomial.X : F[X])))
      exact (stepBasis (d := q - 1) (by omega) 0 (-Polynomial.X : F[X]) (Or.inl rfl)).reindex (digitZero q)
  | m + 1 => by
      let t := langStage F q hq m
      let P : t.Ring[X] := stepPoly q 1 (-t.u * t.prev)
      change Basis (TowerDigit q (m + 1)) F[X] (AdjoinRoot P)
      letI : IsScalarTower F[X] t.Ring (AdjoinRoot P) :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      exact ((langPiBasis m).smulTower
        (stepBasis (d := q) (by omega) 1 (-t.u * t.prev) (Or.inr hq))).reindex (towerDigitSucc q m)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem langPiBasis_zero_apply (i : TowerDigit q 0) :
    langPiBasis F q hq 0 i = (langStage F q hq 0).eta ^ (i.1 : ℕ) := by
  change ((stepBasis (d := q - 1) (by omega) 0 (-Polynomial.X : F[X])
    (Or.inl rfl)).reindex (digitZero q)) i = _
  rw [Basis.reindex_apply, stepBasis_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem langPiBasis_succ_apply (m : ℕ) (i : TowerDigit q m) (j : Fin q) :
    let t := langStage F q hq m
    let P : t.Ring[X] := stepPoly q 1 (-t.u * t.prev)
    langPiBasis F q hq (m + 1) (towerDigitSucc q m (i, j)) =
      AdjoinRoot.of P (langPiBasis F q hq m i) * AdjoinRoot.root P ^ (j : ℕ) := by
  let t := langStage F q hq m
  let P : t.Ring[X] := stepPoly q 1 (-t.u * t.prev)
  letI : Algebra F[X] (AdjoinRoot P) := inferInstance
  letI : IsScalarTower F[X] t.Ring (AdjoinRoot P) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change (((langPiBasis F q hq m).smulTower
    (stepBasis (d := q) (by omega) 1 (-t.u * t.prev) (Or.inr hq))).reindex
    (towerDigitSucc q m)) (towerDigitSucc q m (i, j)) = _
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.smulTower_apply,
    stepBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]

noncomputable instance langTowerGroundAlgebra (m : ℕ) : Algebra F (LangTower F q hq m) :=
  ((algebraMap F[X] (LangTower F q hq m)).comp (Polynomial.C : F →+* F[X])).toAlgebra

/-- Ordinary polynomial powers refine the relative basis to the base-field basis. -/
noncomputable def langMonomialBasis (m : ℕ) :
    Basis (ℕ × TowerDigit q m) F (LangTower F q hq m) := by
  letI : IsScalarTower F F[X] (LangTower F q hq m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (Polynomial.basisMonomials F).smulTower (langPiBasis F q hq m)

#print axioms langTowerBaseMap_X
#print axioms langStage_eta_pow
#print axioms langStage_prev_eq
#print axioms langPiBasis
#print axioms langMonomialBasis
#print axioms langPiBasis_zero_apply
#print axioms langPiBasis_succ_apply

end BinaryPrimeSums.LangTorsor
