/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-!
# LangTowerWeights (TO-AGY-073, Lemma L2)

Characteristic-free basis weight injectivity and Stepanov degree separation for the
Direct `q`-Lang Torsor over any finite field `F_q` (`q ≥ 2`, arbitrary characteristic `p`).

For `m = k - 1` and `N = (q - 1) * q ^ m`, the integral tower basis monomials
`η^a * ∏_{j < m} w_j^{b_j}` (`0 ≤ a < q - 1`, `0 ≤ b_j < q`) carry the integer weights
`langBasisWeight q m a b = a * q ^ m + ∑ j, b_j * (q ^ m - q ^ j)`.
This file proves that:
1. Distinct basis indices `(a, b)` have distinct weights modulo `N = (q - 1) * q ^ m`;
2. Multiplication by `x^n` gives an injective map `(n, a, b) ↦ N * n + langBasisWeight q m a b`;
3. Two-variable Stepanov weights `r + Q * w` with `r < Q` separate `(w, r)` uniquely.
-/

@[expose] public section

namespace BinaryPrimeSums.LangTorsor

open scoped BigOperators

/-- Rank of the `q`-Lang torsor `(F_q[t]/t^k)^×` for `k = m + 1`. -/
def langRank (q m : ℕ) : ℕ := (q - 1) * q ^ m

/-- Base-`q` value of a digit tuple `b : Fin m → Fin q`. -/
def baseQValue (q m : ℕ) (b : Fin m → Fin q) : ℕ :=
  ∑ j : Fin m, (b j).val * q ^ j.val

/-- Integer weight of the tower basis monomial `η^a * ∏_{j < m} w_j^{b_j}`. -/
def langBasisWeight (q m : ℕ) (a : Fin (q - 1)) (b : Fin m → Fin q) : ℕ :=
  a.val * q ^ m + ∑ j : Fin m, (b j).val * (q ^ m - q ^ j.val)

private theorem baseQValue_succ (q m : ℕ) (b : Fin (m + 1) → Fin q) :
    baseQValue q (m + 1) b = (b 0).val + q * baseQValue q m (fun j => b j.succ) := by
  unfold baseQValue
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Every `m`-digit base-`q` value is strictly less than `q ^ m`. -/
theorem baseQValue_lt (q m : ℕ) (b : Fin m → Fin q) :
    baseQValue q m b < q ^ m := by
  induction m with
  | zero =>
    simp [baseQValue]
  | succ m ih =>
    rw [baseQValue_succ, pow_succ']
    have h0 : (b 0).val < q := (b 0).isLt
    have htail : 1 + baseQValue q m (fun j => b j.succ) ≤ q ^ m := by
      have hs := Nat.succ_le_of_lt (ih (fun j => b j.succ))
      omega
    calc
      (b 0).val + q * baseQValue q m (fun j => b j.succ)
          < q + q * baseQValue q m (fun j => b j.succ) := Nat.add_lt_add_right h0 _
      _ = q * (1 + baseQValue q m (fun j => b j.succ)) := by ring
      _ ≤ q * q ^ m := Nat.mul_le_mul_left q htail

/-- Base-`q` evaluation is injective on `Fin m → Fin q`. -/
theorem baseQValue_injective (q m : ℕ) :
    Function.Injective (baseQValue q m) := by
  induction m with
  | zero =>
    intro b₁ b₂ _
    exact Subsingleton.elim b₁ b₂
  | succ m ih =>
    intro b₁ b₂ h
    rw [baseQValue_succ, baseQValue_succ] at h
    have hmod :
        ((b₁ 0).val + q * baseQValue q m (fun j => b₁ j.succ)) % q =
          ((b₂ 0).val + q * baseQValue q m (fun j => b₂ j.succ)) % q :=
      congrArg (· % q) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (b₁ 0).isLt, Nat.mod_eq_of_lt (b₂ 0).isLt] at hmod
    have hmul : q * baseQValue q m (fun j => b₁ j.succ) =
        q * baseQValue q m (fun j => b₂ j.succ) := by
      rw [hmod] at h
      exact Nat.add_left_cancel h
    have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (b₁ 0).isLt
    have htail : (fun j : Fin m => b₁ j.succ) = (fun j : Fin m => b₂ j.succ) :=
      ih (Nat.eq_of_mul_eq_mul_left hq hmul)
    ext j
    refine Fin.cases ?_ (fun i => congrArg Fin.val (congrFun htail i)) j
    exact hmod

/-- Complementary sum identity: `langBasisWeight q m a b + baseQValue q m b` is a multiple of `q ^ m`. -/
theorem langBasisWeight_add_baseQValue {q m : ℕ} (hq : 1 ≤ q)
    (a : Fin (q - 1)) (b : Fin m → Fin q) :
    langBasisWeight q m a b + baseQValue q m b = (a.val + ∑ j : Fin m, (b j).val) * q ^ m := by
  unfold langBasisWeight baseQValue
  rw [add_assoc, ← Finset.sum_add_distrib]
  have hsum :
      (∑ j : Fin m, ((b j).val * (q ^ m - q ^ j.val) + (b j).val * q ^ j.val)) =
        (∑ j : Fin m, (b j).val) * q ^ m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.pow_le_pow_right hq (Nat.le_of_lt j.isLt))]
  rw [hsum, ← Nat.add_mul]

/-- Distinct basis tuples `(a, b)` have distinct weights modulo `langRank q m = (q - 1) * q ^ m`. -/
theorem langBasisWeight_modEq_iff {q m : ℕ} (hq : 2 ≤ q)
    (a₁ a₂ : Fin (q - 1)) (b₁ b₂ : Fin m → Fin q) :
    langBasisWeight q m a₁ b₁ ≡ langBasisWeight q m a₂ b₂ [MOD langRank q m] ↔
      a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have hq1 : 1 ≤ q := by omega
    have hqm_dvd : q ^ m ∣ langRank q m := dvd_mul_left (q ^ m) (q - 1)
    have hmod_qm : langBasisWeight q m a₁ b₁ ≡ langBasisWeight q m a₂ b₂ [MOD q ^ m] :=
      h.of_dvd hqm_dvd
    have hzero₁ : langBasisWeight q m a₁ b₁ + baseQValue q m b₁ ≡ 0 [MOD q ^ m] := by
      rw [langBasisWeight_add_baseQValue hq1]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (q ^ m) _)
    have hzero₂ : langBasisWeight q m a₂ b₂ + baseQValue q m b₂ ≡ 0 [MOD q ^ m] := by
      rw [langBasisWeight_add_baseQValue hq1]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (q ^ m) _)
    have hbase_mod : baseQValue q m b₂ ≡ baseQValue q m b₁ [MOD q ^ m] := by
      calc
        baseQValue q m b₂ ≡ 0 + baseQValue q m b₂ [MOD q ^ m] := by simpa only [zero_add] using Nat.ModEq.refl (baseQValue q m b₂)
        _ ≡ (langBasisWeight q m a₁ b₁ + baseQValue q m b₁) + baseQValue q m b₂ [MOD q ^ m] :=
          hzero₁.symm.add_right _
        _ = (langBasisWeight q m a₁ b₁ + baseQValue q m b₂) + baseQValue q m b₁ := by ring
        _ ≡ (langBasisWeight q m a₂ b₂ + baseQValue q m b₂) + baseQValue q m b₁ [MOD q ^ m] :=
          (hmod_qm.add_right _).add_right _
        _ ≡ 0 + baseQValue q m b₁ [MOD q ^ m] := hzero₂.add_right _
        _ = baseQValue q m b₁ := by simp
    have hbase_eq : baseQValue q m b₂ = baseQValue q m b₁ :=
      hbase_mod.eq_of_lt_of_lt (baseQValue_lt q m b₂) (baseQValue_lt q m b₁)
    have hb : b₁ = b₂ := baseQValue_injective q m hbase_eq.symm
    subst hb
    have ha_mul : a₁.val * q ^ m ≡ a₂.val * q ^ m [MOD (q - 1) * q ^ m] := by
      unfold langBasisWeight langRank at h
      exact Nat.ModEq.add_right_cancel' _ h
    have hdvdZ : ((q - 1 : ℕ) : ℤ) * ((q ^ m : ℕ) : ℤ) ∣
        ((a₂.val : ℤ) - (a₁.val : ℤ)) * ((q ^ m : ℕ) : ℤ) := by
      have hdvd := Nat.modEq_iff_dvd.mp ha_mul
      simpa [Nat.cast_mul, sub_mul] using hdvd
    have hqm_ne : ((q ^ m : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (pow_pos (by omega : 0 < q) m)
    have ha_dvdZ : ((q - 1 : ℕ) : ℤ) ∣ (a₂.val : ℤ) - (a₁.val : ℤ) :=
      (mul_dvd_mul_iff_right hqm_ne).mp hdvdZ
    have ha_mod : a₁.val ≡ a₂.val [MOD q - 1] := Nat.modEq_iff_dvd.mpr ha_dvdZ
    have ha_eq : a₁.val = a₂.val := ha_mod.eq_of_lt_of_lt a₁.isLt a₂.isLt
    exact ⟨Fin.ext ha_eq, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Total tower monomial weight `(n, a, b) ↦ langRank q m * n + langBasisWeight q m a b` is injective. -/
theorem langMonomialWeight_injective {q m : ℕ} (hq : 2 ≤ q) :
    Function.Injective
      (fun p : ℕ × Fin (q - 1) × (Fin m → Fin q) =>
        langRank q m * p.1 + langBasisWeight q m p.2.1 p.2.2) := by
  rintro ⟨n₁, a₁, b₁⟩ ⟨n₂, a₂, b₂⟩ h
  have hmod : langBasisWeight q m a₁ b₁ ≡ langBasisWeight q m a₂ b₂ [MOD langRank q m] := by
    have h₁ : langRank q m * n₁ + langBasisWeight q m a₁ b₁ ≡
        langBasisWeight q m a₁ b₁ [MOD langRank q m] := by
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (langRank q m) n₁)).add_right
        (langBasisWeight q m a₁ b₁)
    have h₂ : langRank q m * n₂ + langBasisWeight q m a₂ b₂ ≡
        langBasisWeight q m a₂ b₂ [MOD langRank q m] := by
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (langRank q m) n₂)).add_right
        (langBasisWeight q m a₂ b₂)
    exact h₁.symm.trans ((congrArg (· % langRank q m) h).trans h₂)
  obtain ⟨rfl, rfl⟩ := (langBasisWeight_modEq_iff hq a₁ a₂ b₁ b₂).mp hmod
  have hmul : langRank q m * n₁ = langRank q m * n₂ := Nat.add_right_cancel h
  have hrank : 0 < langRank q m :=
    mul_pos (by omega) (pow_pos (by omega) m)
  have hn : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hrank hmul
  subst hn
  rfl

/-- Stepanov two-variable weighted degree separation: `r₁ < Q`, `r₂ < Q`, and `r₁ + Q * w₁ = r₂ + Q * w₂`
imply `w₁ = w₂` and `r₁ = r₂`. -/
theorem stepanov_wdeg_injective {Q r₁ r₂ w₁ w₂ : ℕ}
    (hr₁ : r₁ < Q) (hr₂ : r₂ < Q) (h : r₁ + Q * w₁ = r₂ + Q * w₂) :
    w₁ = w₂ ∧ r₁ = r₂ := by
  have hmod : r₁ = r₂ := by
    have hc := congrArg (· % Q) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] using hc
  subst hmod
  have hmul : Q * w₁ = Q * w₂ := Nat.add_left_cancel h
  have hQ : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) hr₁
  exact ⟨Nat.eq_of_mul_eq_mul_left hQ hmul, rfl⟩

#print axioms langBasisWeight_modEq_iff
#print axioms langMonomialWeight_injective
#print axioms stepanov_wdeg_injective

end BinaryPrimeSums.LangTorsor
