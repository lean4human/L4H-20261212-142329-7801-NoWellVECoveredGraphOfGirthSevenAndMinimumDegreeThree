import GThree
import GRing

namespace G7
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h d p q t u x : V} {i : Fin 7}

omit [Fintype V] in
theorem ind_cons {D : Finset V} (hi : Ind G D) (no : ∀ a ∈ D, ¬ G.Adj x a) :
    Ind G (insert x D) := by
  intro a b ha hb hab
  rcases mem_insert.mp ha with rfl | hm <;> rcases mem_insert.mp hb with rfl | hn
  · exact hab.ne rfl
  · exact no _ hn hab
  · exact no _ hm hab.symm
  · exact hi hm hn hab

theorem Clean.opp (C : Clean G c K) (H : Hyp G) (q : V) :
    ∃ i : Fin 7, (i=3 ∨ i=4) ∧ ¬ G.Adj q (c i) := by
  by_cases he : G.Adj q (c 3)
  · exact ⟨4, .inr rfl,fun hf => H.girth.no3 he ((C.edge 3 4).mpr (.inl rfl)) hf.symm⟩
  exact ⟨3, .inl rfl,he⟩

theorem Clean.triple_ind (C : Clean G c K) (hq : Priv G (pair c K 0) h q)
    (hi : i=3 ∨ i=4) (hqi : ¬ G.Adj q (c i)) (hqz : ¬ G.Adj q (c 0)) (d : V) :
    Ind G (triple K h d q (c 0) (c i)) := by
  let F := (K.erase h).erase d
  have sub : F ⊆ K := fun _ ha => (mem_erase.mp (mem_erase.mp ha).2).2
  have hi' : Ind G F := fun _ _ ha hb => C.ind (sub ha) (sub hb)
  unfold triple
  apply ind_cons
  · apply ind_cons
    · exact ind_cons hi' fun _ ha => (C.ext (sub ha)).2 i
    · intro a ha
      rcases mem_insert.mp ha with rfl | hm
      · rw [C.edge]
        rcases hi with rfl | rfl <;> unfold Link <;> decide
      exact (C.ext (sub hm)).2 0
  · intro a ha
    rcases mem_insert.mp ha with rfl | hm
    · exact hqz
    rcases mem_insert.mp hm with rfl | hma
    · exact hqi
    exact fun e => (mem_erase.mp (mem_erase.mp hma).2).1 (hq.2 (C.sub (sub hma)) e.symm)

private theorem opp_geom : ∀ i j : Fin 7, i=3 ∨ i=4 →
    j=2 ∨ j=5 ∨ j=0 ∨ j=i ∨ Link j 0 ∨ Link j i := by
  unfold Link
  decide

theorem Clean.triple_ring (C : Clean G c K) (hi : i=3 ∨ i=4)
    {j : Fin 7} (hx : ¬ Hit G (triple K h d q (c 0) (c i)) (c j)) :
    j=2 ∨ j=5 := by
  have m0 : c 0 ∈ triple K h d q (c 0) (c i) := mem_insert_of_mem (mem_insert_self ..)
  have mi : c i ∈ triple K h d q (c 0) (c i) :=
    mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..))
  rcases opp_geom i j hi with e | e | e | e | e | e
  · exact .inl e
  · exact .inr e
  · exact (hx (.inl (e.symm ▸ m0))).elim
  · subst j
    exact (hx (.inl mi)).elim
  · exact (hx (.inr ⟨_,m0,(C.edge _ _).mpr e⟩)).elim
  exact (hx (.inr ⟨_,mi,(C.edge _ _).mpr e⟩)).elim

end
end G7
