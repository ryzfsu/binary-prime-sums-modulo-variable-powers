/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-!
# Adjoining roots over a splitting field

Counts separable roots and relates the cardinality of a fibre to divisibility.
-/

@[expose] public section

namespace BinaryPrimeSums.LangBombieri

open Polynomial
open scoped BigOperators

section SeparableRoots

/-- Over an algebraically closed field `F`, a monic separable polynomial `Q` has
`(Q.roots.toFinset).card = Q.natDegree`. -/
theorem card_roots_of_separable {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F]
    (Q : F[X]) (_hQ : Q.Monic) (hsep : Q.Separable) :
    Q.roots.toFinset.card = Q.natDegree := by
  classical
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  have hcard : Q.roots.card = Q.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hnodup : Q.roots.Nodup := Polynomial.nodup_roots hsep
  rw [Multiset.toFinset_card_of_nodup hnodup, hcard]

/-- Over a field `F` of characteristic `p` with `q = p ^ f ≥ 2` and `u₀ ≠ 0`,
`X ^ (q - 1) + C u₀ : F[X]` is separable. -/
theorem separable_kummer_step {F : Type*} [Field F] (p f : ℕ) [Fact p.Prime] [CharP F p]
    (hf : 1 ≤ f) {u₀ : F} (hu₀ : u₀ ≠ 0) :
    (Polynomial.X ^ (p ^ f - 1) + Polynomial.C u₀ : F[X]).Separable := by
  let q := p ^ f
  have hq2 : 2 ≤ q := by
    have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
    calc
      2 ≤ p ^ 1 := by simp [hp2]
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  have hq0 : (q : F) = 0 := by
    dsimp [q]
    push_cast
    rw [CharP.cast_eq_zero, zero_pow (by omega)]
  have hqm1 : ((q - 1 : ℕ) : F) = -1 := by
    have h1 : 1 ≤ q := by omega
    rw [Nat.cast_sub h1, hq0, Nat.cast_one, zero_sub]
  have hderiv :
      Polynomial.derivative (Polynomial.X ^ (q - 1) + Polynomial.C u₀ : F[X]) =
        -Polynomial.X ^ (q - 2) := by
    rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero]
    have hsub : q - 1 - 1 = q - 2 := by omega
    rw [hsub, hqm1, map_neg, map_one, neg_one_mul]
  rw [Polynomial.Separable, hderiv]
  refine ⟨Polynomial.C u₀⁻¹, Polynomial.C u₀⁻¹ * Polynomial.X, ?_⟩
  have hpow : Polynomial.X * (-Polynomial.X ^ (q - 2) : F[X]) = -Polynomial.X ^ (q - 1) := by
    have hexp : (q - 2) + 1 = q - 1 := by omega
    rw [mul_neg, ← pow_succ', hexp]
  calc
    Polynomial.C u₀⁻¹ * (Polynomial.X ^ (q - 1) + Polynomial.C u₀) +
        Polynomial.C u₀⁻¹ * Polynomial.X * (-Polynomial.X ^ (q - 2))
        = Polynomial.C u₀⁻¹ * (Polynomial.X ^ (q - 1) + Polynomial.C u₀ +
            Polynomial.X * (-Polynomial.X ^ (q - 2))) := by ring
    _ = Polynomial.C (u₀⁻¹ * u₀) := by rw [hpow]; simp [map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hu₀, map_one]

/-- Over a field `F` of characteristic `p` with `q = p ^ f ≥ 2` and any `c : F`,
`X ^ q - X + C c : F[X]` is separable. -/
theorem separable_artinSchreier_step {F : Type*} [Field F] (p f : ℕ) [Fact p.Prime] [CharP F p]
    (hf : 1 ≤ f) (c : F) :
    (Polynomial.X ^ (p ^ f) - Polynomial.X + Polynomial.C c : F[X]).Separable := by
  let q := p ^ f
  have hq0 : (q : F) = 0 := by
    dsimp [q]
    push_cast
    rw [CharP.cast_eq_zero, zero_pow (by omega)]
  have hderiv :
      Polynomial.derivative (Polynomial.X ^ q - Polynomial.X + Polynomial.C c : F[X]) = -1 := by
    rw [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, hq0, map_zero, zero_mul, zero_sub, add_zero]
  rw [Polynomial.Separable, hderiv]
  exact ⟨0, -1, by ring⟩

end SeparableRoots

section FiberDivisibility

/-- **Opus Lemma B2 (One-Step Fibre Divisibility)**:
Given an `AdjoinRoot P` extension (`P` monic of degree `e ≥ 1`) over `R`, a set `FibR` of
ring homs `R →+* F` (`F` a field) with common divisor `d : R` on `⋂_{φ ∈ FibR} ker φ`,
if every `P.map φ` has `e` distinct roots `R_φ` in `F`, then any `y : AdjoinRoot P`
vanishing at all lifted homs `AdjoinRoot.lift φ α _` is divisible by `AdjoinRoot.of P d`. -/
theorem adjoinRoot_fiber_divisibility_step {R F : Type*} [CommRing R] [Nontrivial R] [Field F]
    (P : R[X]) (hP : P.Monic) {e : ℕ} (he : 1 ≤ e) (hdeg : P.natDegree = e)
    (d : R) (FibR : Set (R →+* F))
    (hIH : ∀ x : R, (∀ φ ∈ FibR, φ x = 0) → d ∣ x)
    (R_roots : (R →+* F) → Finset F)
    (hR_card : ∀ φ ∈ FibR, (R_roots φ).card = e)
    (hR_eval : ∀ φ ∈ FibR, ∀ α ∈ R_roots φ, (P.map φ).eval α = 0)
    (y : AdjoinRoot P)
    (hy : ∀ (φ : R →+* F) (hφ : φ ∈ FibR) (α : F) (hα : α ∈ R_roots φ),
      AdjoinRoot.lift φ α (by simpa [Polynomial.eval_map] using hR_eval φ hφ α hα) y = 0) :
    AdjoinRoot.of P d ∣ y := by
  classical
  let pb := AdjoinRoot.powerBasis' hP
  have hdim : pb.dim = e := hdeg
  let b := pb.basis.reindex (finCongr hdim)
  have hb_apply : ∀ i : Fin e, b i = AdjoinRoot.root P ^ i.val := by
    intro i
    rw [show b = pb.basis.reindex (finCongr hdim) by rfl, Module.Basis.reindex_apply]
    rw [pb.basis_eq_pow]
    rfl
  have hy_rep : y = ∑ i : Fin e, b.repr y i • AdjoinRoot.root P ^ i.val := by
    simpa [hb_apply] using (b.sum_repr y).symm
  have hcoeff_zero : ∀ i : Fin e, ∀ φ ∈ FibR, φ (b.repr y i) = 0 := by
    intro i φ hφ
    let fφ : F[X] := ∑ j : Fin e, Polynomial.C (φ (b.repr y j)) * Polynomial.X ^ j.val
    have hfφ_eval : ∀ α ∈ R_roots φ, fφ.eval α = 0 := by
      intro α hα
      have hlift := hy φ hφ α hα
      have hroot : AdjoinRoot.lift φ α
          (by simpa [Polynomial.eval_map] using hR_eval φ hφ α hα)
          (AdjoinRoot.root P) = α := AdjoinRoot.lift_root _
      have heval_y :
          AdjoinRoot.lift φ α
              (by simpa [Polynomial.eval_map] using hR_eval φ hφ α hα) y =
            fφ.eval α := by
        conv_lhs => rw [hy_rep]
        simp [fφ, Algebra.smul_def, hroot, AdjoinRoot.lift_of,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      exact heval_y.symm.trans hlift
    have hfφ_zero : fφ = 0 := by
      by_contra hne
      have hdeg_lt : fφ.natDegree < e := by
        have hsup_le :
            Finset.univ.sup (fun j : Fin e =>
              (Polynomial.C (φ (b.repr y j)) * Polynomial.X ^ j.val).natDegree) ≤ e - 1 := by
          apply Finset.sup_le_iff.mpr
          intro j hj
          have h1 : (Polynomial.C (φ (b.repr y j)) * Polynomial.X ^ j.val).natDegree ≤
              (Polynomial.C (φ (b.repr y j))).natDegree +
                (Polynomial.X ^ j.val : F[X]).natDegree := Polynomial.natDegree_mul_le
          have h2 : (Polynomial.C (φ (b.repr y j))).natDegree = 0 := Polynomial.natDegree_C _
          have h3 : (Polynomial.X ^ j.val : F[X]).natDegree ≤ j.val :=
            Polynomial.natDegree_X_pow_le j.val
          have hjlt : j.val < e := j.isLt
          omega
        change Finset.fold max 0
          (fun j : Fin e => (Polynomial.C (φ (b.repr y j)) * Polynomial.X ^ j.val).natDegree)
          Finset.univ ≤ e - 1 at hsup_le
        exact (Polynomial.natDegree_sum_le _ _).trans_lt (lt_of_le_of_lt hsup_le (by omega))
      have hsub : R_roots φ ⊆ fφ.roots.toFinset := by
        intro α hα
        simp only [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
        exact hfφ_eval α hα
      have hle_roots : (R_roots φ).card ≤ fφ.roots.toFinset.card :=
        Finset.card_le_card hsub
      have hle : e ≤ fφ.natDegree := by
        calc
          e = (R_roots φ).card := (hR_card φ hφ).symm
          _ ≤ fφ.roots.toFinset.card := hle_roots
          _ ≤ fφ.roots.card := Multiset.toFinset_card_le _
          _ ≤ fφ.natDegree := Polynomial.card_roots' fφ
      omega
    have hval : ∀ j : Fin e, i.val = j.val ↔ j = i := by
      intro j
      constructor
      · intro h
        exact Fin.ext h.symm
      · intro h
        subst j
        rfl
    have hcoeff_i : fφ.coeff i.val = φ (b.repr y i) := by
      simp [fφ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hval]
    rw [hfφ_zero, Polynomial.coeff_zero] at hcoeff_i
    exact hcoeff_i.symm
  have hdvd_i : ∀ i : Fin e, ∃ z : R, b.repr y i = d * z :=
    fun i => hIH (b.repr y i) (hcoeff_zero i)
  choose z hz using hdvd_i
  refine ⟨∑ i : Fin e, z i • AdjoinRoot.root P ^ i.val, ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [hy_rep]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hz i, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
  rfl

end FiberDivisibility

#print axioms card_roots_of_separable
#print axioms separable_kummer_step
#print axioms separable_artinSchreier_step
#print axioms adjoinRoot_fiber_divisibility_step

end BinaryPrimeSums.LangBombieri
