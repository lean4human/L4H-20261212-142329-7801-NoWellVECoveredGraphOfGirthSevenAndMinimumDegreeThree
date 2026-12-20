import GRingGeom

namespace G7

private theorem two_labels : ∀ i j k : Fin 7, Far i j → Far i k → Far j k → False := by
  unfold Far
  decide

private theorem label_pair : ∀ i j : Fin 7, Far i j →
    (i = (i-2)+2 ∧ j = (i-2)+5) ∨ (i = (i-5)+5 ∧ j = (i-5)+2) := by
  unfold Far
  decide

theorem select_labels (P : Fin 7 → Prop)
    (h : ∀ i j, P i → P j → i = j ∨ Far i j) :
    ∃ v : Fin 7, ∀ i, P i → i = v+2 ∨ i = v+5 := by
  by_cases h1 : ∃ i, P i
  · obtain ⟨i,hi⟩ := h1
    by_cases h2 : ∃ j, P j ∧ i ≠ j
    · obtain ⟨j,hj,hij⟩ := h2
      have hf := (h i j hi hj).resolve_left hij
      have pair : ∀ k, P k → i = k ∨ j = k := by
        intro k hk
        by_cases hik : i = k
        · exact .inl hik
        by_cases hjk : j = k
        · exact .inr hjk
        exact False.elim (two_labels _ _ _ hf ((h _ _ hi hk).resolve_left hik)
          ((h _ _ hj hk).resolve_left hjk))
      rcases label_pair i j hf with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact ⟨i-2,fun k hk => (pair k hk).imp (fun e => e.symm.trans ha) (fun e => e.symm.trans hb)⟩
      · exact ⟨i-5,fun k hk => (pair k hk).symm.imp (fun e => e.symm.trans hb) (fun e => e.symm.trans ha)⟩
    · refine ⟨i-2,fun j hj => .inl ?_⟩
      have he : i = j := Classical.byContradiction fun hn => h2 ⟨j,hj,hn⟩
      exact he.symm.trans (sub_add_cancel i 2).symm
  · exact ⟨0,fun i hi => False.elim (h1 ⟨i,hi⟩)⟩

namespace Clean

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  (C : Clean G c K) (H : Hyp G) {h x : V}

include C H

theorem priv_pair (hh : h ∈ K) (j : Fin 7) (x : V) :
    Priv G (pair c K j) h x ↔ InnerPriv G c K h x ∨
      ∃ i, Exclusive G c K h i x ∧ i ≠ j+2 ∧ i ≠ j+5 := by
  constructor
  · intro hp
    have hk : Priv G K h x := ⟨hp.1,fun _ hd hdx =>
      hp.2 (pair_mem.mpr (.inr (.inr hd))) hdx⟩
    have ho : Off c x := by
      intro i he
      subst x
      exact (C.ext hh).2 i hp.1.symm
    by_cases hx : ∃ i, G.Adj (c i) x
    · obtain ⟨i,hi⟩ := hx
      refine .inr ⟨i,⟨⟨ho,hi⟩,hk⟩,?_,?_⟩
      · rintro rfl
        exact (C.ext hh).1 _ (hp.2 (pair_mem.mpr (.inl rfl)) hi).symm
      · rintro rfl
        exact (C.ext hh).1 _ (hp.2 (pair_mem.mpr (.inr (.inl rfl))) hi).symm
    · exact .inl ⟨⟨ho,fun i hi => hx ⟨i,hi⟩⟩,hk⟩
  · rintro (⟨ho,hp⟩ | ⟨i,⟨hr,hp⟩,h1,h2⟩)
    · refine ⟨hp.1,?_⟩
      intro d hd hdx
      rcases pair_mem.mp hd with rfl | rfl | hd
      · exact False.elim (ho.2 _ hdx)
      · exact False.elim (ho.2 _ hdx)
      · exact hp.2 hd hdx
    · refine ⟨hp.1,?_⟩
      intro d hd hdx
      rcases pair_mem.mp hd with rfl | rfl | hd
      · exact False.elim (h1 (C.rim_unique H hr ⟨hr.1,hdx⟩))
      · exact False.elim (h2 (C.rim_unique H hr ⟨hr.1,hdx⟩))
      · exact hp.2 hd hdx

theorem select_contacts (hh : h ∈ K) :
    ∃ v : Fin 7, ∀ i x, Rim G c i x → G.Adj h x → i = v+2 ∨ i = v+5 := by
  let P := fun i => ∃ x, Rim G c i x ∧ G.Adj h x
  obtain ⟨v,hv⟩ := select_labels P (by
    rintro i j ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    exact C.contact_far H (C.ext hh) hx hy ex ey)
  exact ⟨v,fun i x hx he => hv i ⟨x,hx,he⟩⟩

theorem inner_exists (hh : h ∈ K) : ∃ x, InnerPriv G c K h x := by
  obtain ⟨v,hv⟩ := C.select_contacts H hh
  obtain ⟨x,hx⟩ := (C.rotate H v).priv (pair_mem.mpr (.inr (.inr hh)))
  rcases (C.priv_pair H hh v x).mp hx with h | ⟨i,hi,h1,h2⟩
  · exact ⟨x,h⟩
  · exact False.elim ((hv i x hi.1 hi.2.1).elim h1 h2)

end Clean
end G7
