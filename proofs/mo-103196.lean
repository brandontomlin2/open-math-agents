import OMAStatements.S_mo_103196
import Mathlib

namespace OMA.Aux_103196
open Polynomial

lemma two_zero : (2 : (ZMod 2)[X]) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2

lemma supp (s : Finset ℕ) : (∑ k ∈ s, (X : (ZMod 2)[X]) ^ k).support = s := by
  ext n
  rw [mem_support_iff, finsetSum_coeff]
  simp [coeff_X_pow]

lemma w5 (N : ℕ) (h : 6 ≤ N) : (X ^ N + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).support.card = 5 := by
  have : (X ^ N + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) = ∑ k ∈ ({N, 3, 2, 1, 0} : Finset ℕ), X ^ k := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  rw [this, supp]
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp)]
  simp

lemma w6 (N : ℕ) (h : 6 ≤ N) : (X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).support.card = 6 := by
  have : (X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) = ∑ k ∈ ({N, 4, 3, 2, 1, 0} : Finset ℕ), X ^ k := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  rw [this, supp]
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp)]
  simp

lemma w4 (N a : ℕ) (h : 6 ≤ N) (ha : a = 4 ∨ a = 5) :
    (X ^ (N + 1) + X ^ N + X ^ a + 1 : (ZMod 2)[X]).support.card = 4 := by
  have : (X ^ (N + 1) + X ^ N + X ^ a + 1 : (ZMod 2)[X]) = ∑ k ∈ ({N + 1, N, a, 0} : Finset ℕ), X ^ k := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    ring
  rw [this, supp]
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp; omega)]
  simp

end OMA.Aux_103196

open OMA.Aux_103196 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  refine ⟨?_, ?_⟩
  · intro h
    simpa using congrArg (fun q => q.coeff 0) h
  · have e1 : OMA.S_mo_103196.f N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 4 + 1 := by
      unfold OMA.S_mo_103196.f
      linear_combination (X ^ 3 + X ^ 2 + X : (ZMod 2)[X]) * two_zero
    have e2 : OMA.S_mo_103196.g N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 5 + 1 := by
      unfold OMA.S_mo_103196.g
      linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X : (ZMod 2)[X]) * two_zero
    unfold OMA.S_mo_103196.weight
    rw [e1, e2, w4 N 4 hN (by simp), w4 N 5 hN (by simp)]
    unfold OMA.S_mo_103196.f OMA.S_mo_103196.g
    rw [w5 N hN, w6 N hN]
    omega
