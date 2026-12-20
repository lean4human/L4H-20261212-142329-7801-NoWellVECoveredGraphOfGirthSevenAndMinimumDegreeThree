import GClean
import GShort

namespace G7
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}

private theorem link_hit : ∀ i j : Fin 7,
    (j = i+2 ∨ j = i+5 ∨ Link j (i+2) ∨ Link j (i+5)) ↔ j ≠ i := by
  unfold Link
  decide

private theorem link_gap : ∀ i : Fin 7, i+2 ≠ i+5 ∧ ¬ Link (i+2) (i+5) := by
  unfold Link
  decide

namespace Clean
variable (C : Clean G c K)
include C

theorem hit_ring (i j : Fin 7) : Hit G (pair c K i) (c j) ↔ j ≠ i := by
  rw [← link_hit i j]
  constructor
  · rintro (hj | ⟨x,hx,h⟩)
    · rcases pair_mem.mp hj with h | h | h
      · exact .inl (C.inj h)
      · exact .inr (.inl (C.inj h))
      · exact False.elim (C.disjoint j h)
    · rcases pair_mem.mp hx with rfl | rfl | hx
      · exact .inr (.inr (.inl ((C.edge _ _).mp h)))
      · exact .inr (.inr (.inr ((C.edge _ _).mp h)))
      · exact False.elim ((C.ext hx).2 j h)
  · rintro (rfl | rfl | h | h)
    · exact .inl (pair_mem.mpr (.inl rfl))
    · exact .inl (pair_mem.mpr (.inr (.inl rfl)))
    · exact .inr ⟨_,pair_mem.mpr (.inl rfl),(C.edge _ _).mpr h⟩
    · exact .inr ⟨_,pair_mem.mpr (.inr (.inl rfl)),(C.edge _ _).mpr h⟩

theorem off_hit (i : Fin 7) {x : V} (hx : Off c x) :
    Hit G (pair c K i) x ↔ Hit G K x := by
  have hr : ∀ j, G.Adj x (c j) → Hit G K x := by
    intro j h
    obtain ⟨a,ha,he⟩ := C.support (i := j) ⟨hx,h.symm⟩
    exact .inr ⟨a,ha,he.symm⟩
  constructor
  · rintro (h | ⟨y,hy,h⟩)
    · exact .inl (((pair_mem.mp h).resolve_left (hx _)).resolve_left (hx _))
    · rcases pair_mem.mp hy with rfl | rfl | hy
      · exact hr _ h
      · exact hr _ h
      · exact .inr ⟨y,hy,h⟩
  · rintro (h | ⟨y,hy,h⟩)
    · exact .inl (pair_mem.mpr (.inr (.inr h)))
    · exact .inr ⟨y,pair_mem.mpr (.inr (.inr hy)),h⟩

theorem rotate_ind (i : Fin 7) : Ind G (pair c K i) := by
  have he : ¬ G.Adj (c (i+2)) (c (i+5)) := fun h => (link_gap i).2 ((C.edge _ _).mp h)
  intro x y hx hy h
  rcases pair_mem.mp hx with rfl | rfl | hx <;> rcases pair_mem.mp hy with rfl | rfl | hy
  · exact h.ne rfl
  · exact he h
  · exact (C.ext hy).2 _ h
  · exact he h.symm
  · exact h.ne rfl
  · exact (C.ext hy).2 _ h
  · exact (C.ext hx).2 _ h.symm
  · exact (C.ext hx).2 _ h.symm
  · exact C.best.ind (pair_zero.mpr (.inr (.inr hx))) (pair_zero.mpr (.inr (.inr hy))) h

private theorem hit_neighbor (i j : Fin 7) {x : V} (h : G.Adj (c j) x) :
    Hit G (pair c K i) (c j) ∨ Hit G (pair c K i) x := by
  by_cases hj : j = i
  · subst j
    right
    by_cases hx : Off c x
    · obtain ⟨a,ha,he⟩ := C.support (i := i) ⟨hx,h⟩
      exact (C.off_hit i hx).mpr (.inr ⟨a,ha,he.symm⟩)
    · unfold Off at hx
      push Not at hx
      obtain ⟨l,rfl⟩ := hx
      exact (C.hit_ring i l).mpr (fun e => h.ne (congrArg c e.symm))
  · exact .inl ((C.hit_ring i j).mpr hj)

theorem rotate_ve (i : Fin 7) : VE G (pair c K i) := by
  intro x y h
  by_cases hx : Off c x
  · by_cases hy : Off c y
    · rw [C.off_hit i hx,C.off_hit i hy,← C.off_hit 0 hx,← C.off_hit 0 hy]
      exact C.best.ve h
    · unfold Off at hy
      push Not at hy
      obtain ⟨j,rfl⟩ := hy
      exact (C.hit_neighbor i j h.symm).symm
  · unfold Off at hx
    push Not at hx
    obtain ⟨j,rfl⟩ := hx
    exact C.hit_neighbor i j h

theorem pair_card (i : Fin 7) : (pair c K i).card = K.card + 2 := by
  have hne : c (i+2) ≠ c (i+5) := fun he => (link_gap i).1 (C.inj he)
  rw [pair,card_insert_of_notMem (by simp [hne,C.disjoint]),card_insert_of_notMem (C.disjoint _)]

theorem cover_card (i : Fin 7) :
    (covered G (pair c K i)).card = (covered G (pair c K 0)).card := by
  have h : insert (c i) (covered G (pair c K i)) =
      insert (c 0) (covered G (pair c K 0)) := by
    ext x
    by_cases hx : Off c x
    · simp only [mem_insert,covered,mem_filter,mem_univ,true_and,C.off_hit _ hx,hx i,hx 0,false_or]
    · unfold Off at hx
      push Not at hx
      obtain ⟨j,rfl⟩ := hx
      simp [covered,C.hit_ring,C.inj.eq_iff]
      exact iff_of_true (em _) (em _)
  have he := congrArg Finset.card h
  have hn (j : Fin 7) : c j ∉ covered G (pair c K j) := by simp [covered,C.hit_ring]
  rw [card_insert_of_notMem (hn i),card_insert_of_notMem (hn 0)] at he
  exact Nat.succ.inj he

theorem rotate (H : Hyp G) (i : Fin 7) : Best G (pair c K i) := by
  refine ⟨H.tight C.best.toMin ⟨C.rotate_ind i,C.rotate_ve i⟩ ?_,?_⟩
  · rw [C.pair_card,C.pair_card]
  · intro S hs
    rw [C.cover_card]
    exact C.best.max hs

end Clean
end G7
