import GRing

namespace G7

private theorem short_arcs : ∀ i j : Fin 7,
    i = j ∨ Link i j ∨ (Link i (i+1) ∧ Link (i+1) j) ∨
    (Link i (j+1) ∧ Link (j+1) j) ∨ Far i j := by
  unfold Link Far
  decide

private theorem long_arcs : ∀ i j : Fin 7, Far i j →
    (Link i (i+1) ∧ Link (i+1) (i+2) ∧ Link (i+2) j ∧ i ≠ i+2 ∧ i+1 ≠ j) ∨
    (Link i (j+2) ∧ Link (j+2) (j+1) ∧ Link (j+1) j ∧ i ≠ j+1 ∧ j+2 ≠ j) := by
  unfold Link Far
  decide

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}

namespace Clean
variable (C : Clean G c K) (H : Hyp G) {i j : Fin 7} {x y h : V}
include C

private theorem arc (hij : i ≠ j) :
    G.Adj (c i) (c j) ∨
    (∃ k, G.Adj (c i) (c k) ∧ G.Adj (c k) (c j)) ∨
    (Far i j ∧ ∃ k l, G.Adj (c i) (c k) ∧ G.Adj (c k) (c l) ∧ G.Adj (c l) (c j) ∧
      c i ≠ c l ∧ c k ≠ c j) := by
  rcases short_arcs i j with h | h | h | h | h
  · exact False.elim (hij h)
  · exact .inl ((C.edge _ _).mpr h)
  · exact .inr (.inl ⟨_,(C.edge _ _).mpr h.1,(C.edge _ _).mpr h.2⟩)
  · exact .inr (.inl ⟨_,(C.edge _ _).mpr h.1,(C.edge _ _).mpr h.2⟩)
  · refine .inr (.inr ⟨h,?_⟩)
    rcases long_arcs i j h with ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ <;>
      exact ⟨_,_,(C.edge _ _).mpr h1,(C.edge _ _).mpr h2,(C.edge _ _).mpr h3,
        fun e => h4 (C.inj e),fun e => h5 (C.inj e)⟩

include H

theorem rim_unique (hx : Rim G c i x) (hy : Rim G c j x) : i = j := by
  by_contra hne
  have hn : c i ≠ c j := fun e => hne (C.inj e)
  rcases C.arc hne with e | ⟨k,e,f⟩ | ⟨_,k,l,e,f,g,h1,h2⟩
  · exact H.girth.no3 hx.2.symm e hy.2
  · exact H.girth.no4 hx.2.symm e f hy.2 (hx.1 k) hn
  · exact H.girth.no5 hx.2.symm e f g hy.2 (hx.1 k) h1 h2 (hx.1 l).symm hn.symm

theorem rim_ind (hx : Rim G c i x) (hy : Rim G c j y) : ¬ G.Adj x y := by
  intro hxy
  by_cases hne : i = j
  · subst j
    exact H.girth.no3 hx.2 hxy hy.2.symm
  have hn : c i ≠ c j := fun e => hne (C.inj e)
  rcases C.arc hne with e | ⟨k,e,f⟩ | ⟨_,k,l,e,f,g,h1,h2⟩
  · exact H.girth.no4 hx.2.symm e hy.2 hxy.symm (hx.1 j) (hy.1 i).symm
  · exact H.girth.no5 hx.2.symm e f hy.2 hxy.symm (hx.1 k) hn (hy.1 k).symm
      (hx.1 j).symm (hy.1 i)
  · exact H.girth.no6 hx.2.symm e f g hy.2 hxy.symm (hx.1 k) h1 h2 (hy.1 l).symm
      (hx.1 j).symm (hy.1 i)

omit C H in
theorem contact_unique (_C : Clean G c K) (H : Hyp G) (hh : Outside G c h) (hx : Rim G c i x) (hy : Rim G c i y)
    (hxh : G.Adj h x) (hyh : G.Adj h y) : x = y := by
  by_contra hne
  exact H.girth.no4 hxh hx.2.symm hy.2 hyh.symm (hh.1 i) hne

theorem contact_far (hh : Outside G c h) (hx : Rim G c i x) (hy : Rim G c j y)
    (hxh : G.Adj h x) (hyh : G.Adj h y) : i = j ∨ Far i j := by
  by_cases hne : i = j
  · exact .inl hne
  have hn : c i ≠ c j := fun e => hne (C.inj e)
  have hxy : x ≠ y := by
    intro he
    subst y
    exact hne (C.rim_unique H hx hy)
  rcases C.arc hne with e | ⟨k,e,f⟩ | ⟨hf,_⟩
  · exact False.elim (H.girth.no5 hxh hx.2.symm e hy.2 hyh.symm (hh.1 i) (hx.1 j)
      (hy.1 i).symm (hh.1 j).symm hxy.symm)
  · exact False.elim (H.girth.no6 hxh hx.2.symm e f hy.2 hyh.symm (hh.1 i) (hx.1 k)
      hn (hy.1 k).symm (hh.1 j).symm hxy.symm)
  · exact .inr hf

end Clean
end G7
