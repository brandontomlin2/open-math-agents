import OMAStatements.S_mo_96334
import Mathlib

namespace OMA.Aux_mo_96334

def egyptNat (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun k : Fin n => Finset.range (k.val + 2)).filter
    (fun b : Fin n → ℕ => ∑ k : Fin n, b k * (60 / (k.val + 1)) = 60)).card

theorem eq_nat (n : ℕ) (hn : n ≤ 6) : OMA.S_mo_96334.egyptCount n = egyptNat n := by
  unfold OMA.S_mo_96334.egyptCount egyptNat
  congr 1
  apply Finset.filter_congr
  intro b _
  have hd : ∀ k : Fin n, (k.val + 1) ∣ 60 := by
    intro k
    have : k.val < 6 := by omega
    interval_cases (k.val) <;> norm_num
  have hc : (∑ k : Fin n, (b k : ℚ) / ((k.val : ℚ) + 1)) * 60 = ((∑ k : Fin n, b k * (60 / (k.val + 1)) : ℕ) : ℚ) := by
    rw [Finset.sum_mul]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.cast_div (hd k) (by positivity)]
    push_cast
    field_simp
  constructor
  · intro h
    rw [h] at hc
    have : ((∑ k : Fin n, b k * (60 / (k.val + 1)) : ℕ) : ℚ) = 60 := by rw [← hc]; norm_num
    exact_mod_cast this
  · intro h
    rw [h] at hc
    push_cast at hc
    linarith

end OMA.Aux_mo_96334

theorem OMA.solution : type_of% @OMA.S_mo_96334.main := by
  calc (List.range 6).map (fun i => OMA.S_mo_96334.egyptCount (i + 1))
      = (List.range 6).map (fun i => OMA.Aux_mo_96334.egyptNat (i + 1)) :=
        List.map_congr_left (fun i hi => OMA.Aux_mo_96334.eq_nat _ (by simp at hi; omega))
    _ = [1, 2, 3, 5, 6, 13] := by decide +kernel
