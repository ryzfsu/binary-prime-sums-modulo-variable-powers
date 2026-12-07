/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangTower
public import BinaryPrimeSums.SplitAdjoin

@[expose] public section

open Polynomial

namespace BinaryPrimeSums.LangTorsor

variable (F : Type*) [Field F] [IsAlgClosed F] (p f : ℕ)
variable [Fact p.Prime] [CharP F p]
variable (hq : 2 ≤ p ^ f) (u₀ : F)

def towerFiber (m : ℕ) : Set (LangTower F (p ^ f) hq m →+* F) :=
  {P | P.comp (langTowerBaseMap F (p ^ f) hq m) = Polynomial.evalRingHom u₀}

theorem tower_fiber_dvd (hf : 1 ≤ f) (hu₀ : u₀ ≠ 0) (m : ℕ) (y : LangTower F (p ^ f) hq m)
    (hy : ∀ P ∈ towerFiber F p f hq u₀ m, P y = 0) :
    langTowerBaseMap F (p ^ f) hq m (X - C u₀) ∣ y := by
  classical
  induction m with
  | zero =>
    let q := p ^ f
    let P : F[X][X] := stepPoly (q - 1) 0 (-Polynomial.X)
    let e := q - 1
    let ev := Polynomial.evalRingHom u₀
    have he : 1 ≤ e := by dsimp [e, q]; omega
    have hmonic : P.Monic := stepPoly_monic he (Or.inl rfl)
    have hdeg : P.natDegree = e := stepPoly_natDegree he (Or.inl rfl)
    let R : (F[X] →+* F) → Finset F := fun φ => ((P.map φ).roots).toFinset
    have hmap : P.map ev = (X ^ e + C u₀ : F[X]) := by
      simp [P, stepPoly, ev, e, sub_neg_eq_add]
    change AdjoinRoot.of P (X - C u₀) ∣ y
    refine LangBombieri.adjoinRoot_fiber_divisibility_step P hmonic he hdeg _
      ({ev} : Set (F[X] →+* F)) ?_ R ?_ ?_ y ?_
    · intro g hg
      exact dvd_iff_isRoot.mpr (hg ev (Set.mem_singleton _))
    · intro φ hφ
      have hφ' : φ = ev := hφ
      subst φ
      dsimp [R]
      rw [hmap]
      have hdeg' : (X ^ e + C u₀ : F[X]).natDegree = e := natDegree_X_pow_add_C
      exact (LangBombieri.card_roots_of_separable (X ^ e + C u₀)
        (monic_X_pow_add_C _ (by omega)) (LangBombieri.separable_kummer_step p f hf hu₀)).trans hdeg'
    · intro φ hφ α hα
      have hφ' : φ = ev := hφ
      subst φ
      have hne : P.map ev ≠ 0 := (hmonic.map ev).ne_zero
      exact (mem_roots hne).mp (Multiset.mem_toFinset.mp hα)
    · intro φ hφ α hα
      apply hy
      change (AdjoinRoot.lift φ α _).comp (AdjoinRoot.of P) = ev
      rw [AdjoinRoot.lift_comp_of]
      exact hφ
  | succ m ih =>
    let q := p ^ f
    let stage := langStage F q hq m
    let P := stepPoly q 1 (-stage.u * stage.prev)
    have he : 1 ≤ q := by omega
    have hmonic : P.Monic := stepPoly_monic he (Or.inr hq)
    have hdeg : P.natDegree = q := stepPoly_natDegree he (Or.inr hq)
    let R : (stage.Ring →+* F) → Finset F := fun φ => ((P.map φ).roots).toFinset
    change AdjoinRoot.of P (langTowerBaseMap F q hq m (X - C u₀)) ∣ y
    refine LangBombieri.adjoinRoot_fiber_divisibility_step P hmonic he hdeg _
      (towerFiber F p f hq u₀ m) ih R ?_ ?_ y ?_
    · intro φ _
      exact (LangBombieri.card_roots_of_separable _ (hmonic.map φ)
        (by
          have hm : P.map φ = X ^ q - X + C (φ stage.u * φ stage.prev) := by
            simp [P, stepPoly, sub_neg_eq_add, neg_mul]
          rw [hm]
          exact LangBombieri.separable_artinSchreier_step p f hf _)).trans
        ((hmonic.natDegree_map φ).trans hdeg)
    · intro φ _ α hα
      exact (mem_roots (hmonic.map φ).ne_zero).mp (Multiset.mem_toFinset.mp hα)
    · intro φ hφ α hα
      apply hy
      have hroot : eval₂ φ α P = 0 := by
        rw [← eval_map]
        exact (mem_roots (hmonic.map φ).ne_zero).mp (Multiset.mem_toFinset.mp hα)
      change ((AdjoinRoot.lift φ α hroot).comp (AdjoinRoot.of P)).comp
        (langTowerBaseMap F q hq m) = Polynomial.evalRingHom u₀
      rw [AdjoinRoot.lift_comp_of]
      exact hφ

#print axioms tower_fiber_dvd

end BinaryPrimeSums.LangTorsor
