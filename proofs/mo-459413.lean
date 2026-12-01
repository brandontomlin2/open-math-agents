import OMAStatements.S_mo_459413
import Mathlib

namespace OMA.Aux_mo_459413

def prism : SimpleGraph (Fin 3 × Fin 2) where
  Adj v w := (v.2 = w.2 ∧ v.1 ≠ w.1) ∨ (v.1 = w.1 ∧ v.2 ≠ w.2)
  symm := ⟨by
    rintro v w (⟨h1, h2⟩ | ⟨h1, h2⟩)
    exacts [Or.inl ⟨h1.symm, h2.symm⟩, Or.inr ⟨h1.symm, h2.symm⟩]⟩
  loopless := ⟨by
    intro v h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h rfl⟩

theorem prism_deg : ∀ v, Nat.card (prism.neighborSet v) = 3 := by
  intro v
  let _ : DecidableRel prism.Adj := fun v w => by
    unfold prism; exact inferInstanceAs (Decidable (_ ∨ _))
  have key : ∀ v, (Finset.univ.filter (prism.Adj v)).card = 3 := by decide
  have : prism.neighborSet v = ↑(Finset.univ.filter (prism.Adj v)) := by
    ext w; simp
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact key v

theorem prism_vt : OMA.S_mo_459413.VertexTransitive prism := by
  intro v w
  refine ⟨{ toEquiv := Equiv.prodCongr (Equiv.addRight (w.1 - v.1)) (Equiv.addRight (w.2 - v.2)),
            map_rel_iff' := ?_ }, ?_⟩
  · intro a b
    simp [prism]
  · apply Prod.ext <;> simp [RelIso.coe_fn_mk, Equiv.prodCongr]

theorem prism_not_uniform : ¬ OMA.S_mo_459413.UniformMaximalCliques prism := by
  intro h
  have hs : Maximal prism.IsClique ({(0,0),(1,0),(2,0)} : Set (Fin 3 × Fin 2)) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [prism]
    · intro c hc hsub x hx
      have h0 := hc (hsub (by simp : ((0:Fin 3),(0:Fin 2)) ∈ _)) hx
      have h1 := hc (hsub (by simp : ((1:Fin 3),(0:Fin 2)) ∈ _)) hx
      have h2 := hc (hsub (by simp : ((2:Fin 3),(0:Fin 2)) ∈ _)) hx
      rcases x with ⟨i, b⟩
      fin_cases i <;> fin_cases b <;> simp_all [prism]
  have ht : Maximal prism.IsClique ({(0,0),(0,1)} : Set (Fin 3 × Fin 2)) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [prism]
    · intro c hc hsub x hx
      have h0 := hc (hsub (by simp : ((0:Fin 3),(0:Fin 2)) ∈ _)) hx
      have h1 := hc (hsub (by simp : ((0:Fin 3),(1:Fin 2)) ∈ _)) hx
      rcases x with ⟨i, b⟩
      fin_cases i <;> fin_cases b <;> simp_all [prism]
  have := h _ _ hs ht
  have c3 : Cardinal.mk ↥({(0,0),(1,0),(2,0)} : Set (Fin 3 × Fin 2)) = 3 := by
    rw [show ({(0,0),(1,0),(2,0)} : Set (Fin 3 × Fin 2)) = ↑({(0,0),(1,0),(2,0)} : Finset (Fin 3 × Fin 2)) by simp]
    rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset]
    have : ({(0,0),(1,0),(2,0)} : Finset (Fin 3 × Fin 2)).card = 3 := by decide
    rw [this]; norm_num
  have c2 : Cardinal.mk ↥({(0,0),(0,1)} : Set (Fin 3 × Fin 2)) = 2 := by
    rw [show ({(0,0),(0,1)} : Set (Fin 3 × Fin 2)) = ↑({(0,0),(0,1)} : Finset (Fin 3 × Fin 2)) by simp]
    rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset]
    have : ({(0,0),(0,1)} : Finset (Fin 3 × Fin 2)).card = 2 := by decide
    rw [this]; norm_num
  rw [c3, c2] at this
  norm_num at this


universe u
open OMA.S_mo_459413

theorem exists_max {V : Type u} (G : SimpleGraph V) (t : Set V) (ht : G.IsClique t) :
    ∃ t', t ⊆ t' ∧ Maximal G.IsClique t' := by
  obtain ⟨m, hm, hmax⟩ := zorn_subset_nonempty {s : Set V | G.IsClique s} (by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    rcases hchain.total ha hb with hab | hba
    · exact hc hb (hab hxa) hyb hxy
    · exact hc ha hxa (hba hyb) hxy) t ht
  exact ⟨m, hm, hmax⟩

theorem part1 {V : Type u} (G : SimpleGraph V) : UniformMaximalCliques G ↔ WellCovered Gᶜ := by
  have hI : Gᶜ.IsIndepSet = G.IsClique := by
    funext s; exact propext (SimpleGraph.isIndepSet_compl G)
  unfold WellCovered
  rw [hI]
  constructor
  · intro h s hs t ht
    obtain ⟨t', hsub, ht'⟩ := exists_max G t ht
    calc Cardinal.mk t ≤ Cardinal.mk t' := Cardinal.mk_le_mk_of_subset hsub
      _ = Cardinal.mk s := h t' s ht' hs
  · intro h s t hs ht
    exact le_antisymm (h t ht s hs.1) (h s hs t ht.1)

theorem card_pair {V : Type u} (a b : V) (h : a ≠ b) : Cardinal.mk ↥({a, b} : Set V) = 2 := by
  classical
  rw [show ({a, b} : Set V) = ↑({a, b} : Finset V) by simp, Finset.coe_sort_coe,
    Cardinal.mk_coe_finset, Finset.card_pair h]
  norm_num

theorem h1 {V : Type u} {G : SimpleGraph V} (hG : G.CliqueFree 3) {s : Set V} (hs : G.IsClique s)
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : s = {a, b} := by
  classical
  ext c
  constructor
  · intro hc
    by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    apply hG ({a, b, c} : Finset V)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      have mem : ∀ x, x ∈ (↑({a, b, c} : Finset V) : Set V) → x ∈ s := by
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      exact hs (mem x hx) (mem y hy) hxy
    · exact Finset.card_eq_three.mpr ⟨a, b, c, hab, fun h => hne.1 h.symm, fun h => hne.2 h.symm, rfl⟩
  · rintro (rfl | rfl)
    · exact ha
    · exact hb

theorem pair_clique {V : Type u} {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    G.IsClique ({a, b} : Set V) := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact h
  · exact h.symm
  · exact absurd rfl hxy

theorem h2 {V : Type u} {G : SimpleGraph V} (hG : G.CliqueFree 3) {a b : V} (h : G.Adj a b) :
    Maximal G.IsClique ({a, b} : Set V) := by
  refine ⟨pair_clique h, fun t ht hsub => ?_⟩
  exact (h1 hG ht (hsub (by simp)) (hsub (by simp)) h.ne).le

theorem h3 {V : Type u} {G : SimpleGraph V} {v : V} (hv : G.IsIsolated v) :
    Maximal G.IsClique ({v} : Set V) := by
  refine ⟨Set.pairwise_singleton _ _, fun t ht hsub x hx => ?_⟩
  by_contra hxv
  have hxv' : x ≠ v := by simpa using hxv
  exact hv x (ht (hsub rfl) hx hxv'.symm)

theorem max_nonempty {V : Type u} {G : SimpleGraph V} {s : Set V} (hs : Maximal G.IsClique s)
    (v : V) : s.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  have := hs.2 (y := {v}) (Set.pairwise_singleton _ _) (Set.empty_subset _) rfl
  exact absurd this (by simp)

theorem bot_card {V : Type u} {s : Set V} (hs : Maximal (⊥ : SimpleGraph V).IsClique s) (v : V) :
    Cardinal.mk s = 1 := by
  obtain ⟨x, hx⟩ := max_nonempty hs v
  have : s = {x} := by
    apply Set.Subsingleton.eq_singleton_of_mem _ hx
    intro a ha b hb
    by_contra hab
    exact hs.1 ha hb hab
  rw [this, Cardinal.mk_singleton]

theorem noniso_card {V : Type u} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    (hn : ∀ v : V, ¬ G.IsIsolated v) {s : Set V} (hs : Maximal G.IsClique s) (v : V) :
    Cardinal.mk s = 2 := by
  obtain ⟨x, hx⟩ := max_nonempty hs v
  have hx' := hn x
  simp only [SimpleGraph.IsIsolated, not_forall, not_not] at hx'
  obtain ⟨w, hw⟩ := hx'
  have : ∃ b ∈ s, b ≠ x := by
    by_contra hne
    push_neg at hne
    have hsub : s ⊆ {x, w} := fun b hb => by simp [hne b hb]
    have := hs.2 (pair_clique hw) (fun b hb => by
      have := hne b hb
      subst this
      simp) 
    have hws : w ∈ s := this (by simp)
    exact hw.ne (hne w hws).symm
  obtain ⟨b, hb, hbx⟩ := this
  rw [h1 hG hs.1 hx hb hbx.symm]
  exact card_pair x b hbx.symm

theorem part2 {V : Type u} {G : SimpleGraph V} (hG : G.CliqueFree 3) :
    UniformMaximalCliques G ↔ G = ⊥ ∨ ∀ v : V, ¬ G.IsIsolated v := by
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    obtain ⟨hne, v, hv⟩ := hcon
    obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
    have := h _ _ (h2 hG hab) (h3 hv)
    rw [card_pair a b hab.ne, Cardinal.mk_singleton] at this
    norm_num at this
  · intro h s t hs ht
    by_cases hV : Nonempty V
    · obtain ⟨v⟩ := hV
      rcases h with rfl | hn
      · rw [bot_card hs v, bot_card ht v]
      · rw [noniso_card hG hn hs v, noniso_card hG hn ht v]
    · rw [not_nonempty_iff] at hV
      rw [Set.eq_empty_of_isEmpty s, Set.eq_empty_of_isEmpty t]

end OMA.Aux_mo_459413

theorem OMA.solution : type_of% @OMA.S_mo_459413.main := by
  refine ⟨fun V G => ⟨OMA.Aux_mo_459413.part1 G, fun hG => OMA.Aux_mo_459413.part2 hG⟩,
    ⟨OMA.Aux_mo_459413.prism, OMA.Aux_mo_459413.prism_deg, OMA.Aux_mo_459413.prism_vt,
      OMA.Aux_mo_459413.prism_not_uniform⟩⟩
