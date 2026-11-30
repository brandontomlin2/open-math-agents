import OMAStatements.S_mo_446259
import Mathlib

namespace OMA.Aux_mo_446259
open OMA.S_mo_446259

lemma before_lt {n : ℕ} {p : Finset (Equiv.Perm (Fin n))} {u v : Fin n} (h : before p u v) : u < v := h.1

lemma before_trans {n : ℕ} {p : Finset (Equiv.Perm (Fin n))} {u v w : Fin n}
    (h1 : before p u v) (h2 : before p v w) : before p u w :=
  ⟨lt_trans h1.1 h2.1, fun q hq => lt_trans (h1.2 q hq) (h2.2 q hq)⟩

noncomputable def lenF {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) : Fin n → ℕ :=
  WellFounded.fix (wellFounded_lt (α := Fin n)) (fun v ih =>
    1 + (Finset.univ.filter (fun u => before p u v)).attach.sup
      (fun u => ih u.1 (before_lt (Finset.mem_filter.1 u.2).2)))

lemma lenF_eq {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) :
    lenF p v = 1 + (Finset.univ.filter (fun u => before p u v)).sup (lenF p) := by
  rw [lenF, WellFounded.fix_eq]
  rw [← lenF]
  congr 1
  exact Finset.sup_attach _ _

lemma chain_exists {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) :
    ∃ s : List (Fin n), (v :: s).Pairwise (fun v u => before p u v) ∧
      (v :: s).length = lenF p v := by
  induction v using WellFounded.induction (wellFounded_lt (α := Fin n)) with
  | _ v ih =>
    by_cases hne : (Finset.univ.filter (fun u => before p u v)).Nonempty
    · obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup _ hne (lenF p)
      have hu' := (Finset.mem_filter.1 hu).2
      obtain ⟨s, hs1, hs2⟩ := ih u (before_lt hu')
      refine ⟨u :: s, ?_, ?_⟩
      · refine List.Pairwise.cons ?_ hs1
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hu'
        · exact before_trans (List.rel_of_pairwise_cons hs1 hw) hu'
      · rw [lenF_eq, hsup, ← hs2]
        simp [add_comm]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨[], by simp, ?_⟩
      rw [lenF_eq, hne]
      simp

lemma chain_le {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (t : List (Fin n)) :
    ∀ v : Fin n, (v :: t).Pairwise (fun v u => before p u v) → (v :: t).length ≤ lenF p v := by
  induction t with
  | nil => intro v _; rw [lenF_eq]; simp
  | cons u t ih =>
    intro v hv
    have h1 : before p u v := List.rel_of_pairwise_cons hv (List.mem_cons_self)
    have h2 := ih u (List.Pairwise.of_cons hv)
    have h3 : lenF p u ≤ (Finset.univ.filter (fun u => before p u v)).sup (lenF p) :=
      Finset.le_sup (f := lenF p) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    rw [lenF_eq]
    simp only [List.length_cons] at h2 ⊢
    omega

end OMA.Aux_mo_446259

theorem OMA.solution : type_of% @OMA.S_mo_446259.main := by
  intro n p
  refine ⟨OMA.Aux_mo_446259.lenF p, OMA.Aux_mo_446259.lenF_eq p, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[], by simp, by simp, fun t _ => by
      cases t with
      | nil => simp
      | cons a _ => exact a.elim0⟩
  · haveI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) ⟨0, Finset.mem_univ _⟩
      (OMA.Aux_mo_446259.lenF p)
    obtain ⟨s, hs1, hs2⟩ := OMA.Aux_mo_446259.chain_exists p v
    refine ⟨v :: s, hs1, by rw [hs2, hv], fun t ht => ?_⟩
    cases t with
    | nil => simp
    | cons a t' =>
      have := OMA.Aux_mo_446259.chain_le p t' a ht
      rw [hs2, ← hv]
      exact this.trans (Finset.le_sup (f := OMA.Aux_mo_446259.lenF p) (Finset.mem_univ a))
