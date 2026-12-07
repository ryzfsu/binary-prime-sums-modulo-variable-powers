/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangTowerWeightedNorm
public import BinaryPrimeSums.TowerAuxiliary
public import BinaryPrimeSums.TowerNormCount
public import BinaryPrimeSums.LangTowerTwist

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

theorem tower_fibre_upper {K E : Type*} [Field K] [Field E] [Algebra K E] [IsAlgClosed E]
    (p f m W S : ℕ) [Fact p.Prime] [CharP K p] [CharP E p]
    (hf : 1 ≤ f) (hq : 2 ≤ p ^ f) (hS : 2 * W + 5 ≤ S)
    (hW : ∀ i : TowerDigit (p ^ f) m, langBasisWeight (p ^ f) m i.1 i.2 ≤ W)
    (hone : towerWeightedDegree K (p ^ f) m hq 1 = 0)
    (hnorm_deg : ∀ (y : LangTower K (p ^ f) hq m) (D : ℕ),
      towerWeightedDegree K (p ^ f) m hq y ≤ (D : WithBot ℕ) →
        (Algebra.leftMulMatrix (langPiBasis K (p ^ f) hq m) y).det.natDegree ≤ D)
    (s : Finset E) (hs : ∀ u ∈ s, u ≠ 0)
    (c0 : K) (hc0 : c0 ^ (p ^ f - 1) = 1)
    (a : ℕ → K) (ha0 : a 0 = 1) (ha_fix : ∀ t : ℕ, a t ^ (p ^ f) = a t)
    (φ : E →+* E) (hφ : ∀ x : E, φ x = x ^ S)
    (hφ_alg : ∀ c : K, φ (algebraMap K E c) = algebraMap K E c)
    (htwist_eval : ∀ u ∈ s, ∀ P : LangTower E (p ^ f) hq m →+* E,
      P.comp (langTowerBaseMap E (p ^ f) hq m) = Polynomial.evalRingHom u →
        let g := P.comp (towerBaseChange (algebraMap K E) (p ^ f) hq m).val
        ∀ y : LangTower K (p ^ f) hq m,
          g y ^ (S ^ 2) =
            g (langTowerTwistLinearMap K (p ^ f) hq p f rfl c0 hc0 a ha0 ha_fix m y)) :
    langRank (p ^ f) m * s.card ≤ (S - 1) + S * (S + 3 * W + 3) := by
  classical
  let twist := langTowerTwistLinearMap K (p ^ f) hq p f rfl c0 hc0 a ha0 ha_fix m
  have hmul := towerWeightedDegree_mul K (p ^ f) hq m
  have htw_le : ∀ i, towerWeightedDegree K (p ^ f) m hq
      (twist (langMonomialBasis K (p ^ f) hq m i)) ≤ (Bombieri.weight (p ^ f) m i : WithBot ℕ) :=
    langTowerTwist_monomial_weight_le K (p ^ f) hq p f rfl c0 hc0 a ha0 ha_fix m hmul hone
  obtain ⟨c, hker, hy_ne, hy_deg⟩ :=
    tower_bombieri_auxiliary K (p ^ f) m hq hmul hone W S hS hW twist htw_le
  let I := Bombieri.weightIndices (p ^ f) m (S - 1)
  let J := Bombieri.weightIndices (p ^ f) m (S + 3 * W + 3)
  let bm := langMonomialBasis K (p ^ f) hq m
  let y : LangTower K (p ^ f) hq m := ∑ idx ∈ I ×ˢ J, c idx • (bm idx.1 * (bm idx.2) ^ S)
  have hnorm : (Algebra.leftMulMatrix (langPiBasis K (p ^ f) hq m) y).det ≠ 0 := by
    apply WittTower.det_ne_zero_of_mulVec_injective
    intro v hv
    let b := langPiBasis K (p ^ f) hq m
    let x : LangTower K (p ^ f) hq m := ∑ j, v j • b j
    have hyx : y * x = 0 := by
      apply b.repr.injective
      rw [map_zero]
      ext i
      rw [Finsupp.zero_apply]
      have hrepr : b.repr (y * x) i = (Algebra.leftMulMatrix b y).mulVec v i := by
        have hmul_smul : ∀ j : TowerDigit (p ^ f) m, y * (v j • b j) = v j • (y * b j) := by
          intro j
          rw [Algebra.smul_def, Algebra.smul_def]
          ring
        simp only [x, Finset.mul_sum, hmul_smul, map_sum, map_smul,
          Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Algebra.leftMulMatrix_eq_repr_mul]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hrepr, hv, Pi.zero_apply]
    have : IsDomain (LangTower K (p ^ f) hq m) := langTower_isDomain K (p ^ f) hq m
    have hx0 : x = 0 := (mul_eq_zero.mp hyx).resolve_left hy_ne
    funext j
    have hxj := congrArg (fun z => b.repr z j) hx0
    simp only [x, map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply] at hxj
    rw [Finset.sum_eq_single j] at hxj
    · simpa using hxj
    · intro k _ hkj
      simp [hkj]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j))
  have hy_vanish : ∀ u ∈ s, ∀ P : LangTower E (p ^ f) hq m →+* E,
      P.comp (langTowerBaseMap E (p ^ f) hq m) = Polynomial.evalRingHom u →
        P ((towerBaseChange (algebraMap K E) (p ^ f) hq m).val y) = 0 := by
    intro u hu P hP
    let g : LangTower K (p ^ f) hq m →+* E :=
      P.comp (towerBaseChange (algebraMap K E) (p ^ f) hq m).val
    change g y = 0
    have hg_scalar : ∀ t : K,
        g (algebraMap K (LangTower K (p ^ f) hq m) t) = algebraMap K E t := by
      intro t
      change g ((algebraMap K[X] (LangTower K (p ^ f) hq m)) (Polynomial.C t)) = _
      rw [langTower_algebraMap]
      change P ((towerBaseChange (algebraMap K E) (p ^ f) hq m).val
        (langTowerBaseMap K (p ^ f) hq m (Polynomial.C t))) = _
      rw [(towerBaseChange (algebraMap K E) (p ^ f) hq m).property.2.2 (Polynomial.C t),
        Polynomial.map_C]
      have he := DFunLike.congr_fun hP (Polynomial.C (algebraMap K E t))
      change P (langTowerBaseMap E (p ^ f) hq m (Polynomial.C (algebraMap K E t))) =
        Polynomial.eval u (Polynomial.C (algebraMap K E t)) at he
      simpa only [Polynomial.eval_C] using he
    have hgy_pow : (g y) ^ S = 0 := by
      rw [← hφ (g y)]
      have hsum : g y =
          ∑ idx ∈ I ×ˢ J, algebraMap K E (c idx) * (g (bm idx.1) * (g (bm idx.2)) ^ S) := by
        simp only [y, map_sum, Algebra.smul_def, map_mul, map_pow, hg_scalar]
      rw [hsum, map_sum]
      have hker_g : g (∑ idx ∈ I ×ˢ J, c idx • ((bm idx.1) ^ S * twist (bm idx.2))) = 0 := by
        rw [hker, map_zero]
      rw [← hker_g, map_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [map_mul, map_mul, map_pow, hφ_alg, hφ (g (bm idx.1)), hφ (g (bm idx.2)),
        ← pow_mul, ← sq, htwist_eval u hu P hP (bm idx.2),
        Algebra.smul_def, map_mul, map_mul, map_pow, hg_scalar]
    by_contra hne
    exact (pow_ne_zero S hne) hgy_pow
  have hbound := tower_fiber_card_mul_le_norm_degree p f hf hq m s hs y hnorm hy_vanish
  have hcard : Fintype.card (TowerDigit (p ^ f) m) = langRank (p ^ f) m := by
    simp [TowerDigit, langRank]
  rw [hcard] at hbound
  exact hbound.trans (hnorm_deg y ((S - 1) + S * (S + 3 * W + 3)) hy_deg)

#print axioms tower_fibre_upper

end BinaryPrimeSums.LangTorsor
