import GDouble

namespace G7
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h t d u p q x : V} {i j : Fin 7}

theorem Clean.outEffect (C : Clean G c K) (H : Hyp G)
    (hh : h ∈ K) (hp : Priv G K h p) (hd : d ∈ K) (ne : d ≠ h)
    (hu : Priv G K d u) (pu : G.Adj p u) (x : V) :
    Priv G (insert u (K.erase d)) h x ↔ Priv G K h x ∧ x ≠ p := by
  have hn : h ≠ u := fun e => privOff C.ind hd hu (e ▸ hh)
  constructor
  · intro hx
    have xp : x ≠ p := by
      rintro rfl
      exact hn (hx.2 (mem_insert_self ..) pu.symm).symm
    refine ⟨⟨hx.1, fun y my yx => ?_⟩,xp⟩
    by_cases yd : y=d
    · subst y
      have xu : x ≠ u := fun e => ne (hu.2 hh (e ▸ hx.1)).symm
      have pd : p ≠ d := fun e => privOff C.ind hh hp (e.symm ▸ hd)
      exact (H.girth.no5 hp.1 pu hu.1.symm yx hx.1.symm hn pd xu.symm ne xp).elim
    exact hx.2 (mem_insert_of_mem (mem_erase.mpr ⟨yd,my⟩)) yx
  · rintro ⟨hx,xp⟩
    refine ⟨hx.1,fun y my yx => ?_⟩
    rcases mem_insert.mp my with rfl | m
    · exact (H.girth.no4 hp.1 pu yx hx.1.symm hn xp.symm).elim
    exact hx.2 (mem_erase.mp m).2 yx

theorem Sole.noPureAux (s : Sole G c K h t) (H : Hyp G) (C : Clean G c K)
    (hp : Exclusive G c K h i p) (hq : Exclusive G c K h j q) (ij : i ≠ j)
    (hd : d ∈ K) (ne : d ≠ h) (hu : Priv G K d u) (pu : G.Adj p u)
    (C' : Clean G c (insert u (K.erase d))) : False := by
  have pq : q ≠ p := by
    rintro rfl
    exact ij (C.rim_unique H hp.1 hq.1)
  have he := C.outEffect H s.mem hp.2 hd ne hu pu
  have s' : Sole G c (insert u (K.erase d)) h t := by
    refine ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne.symm,s.mem⟩),
      ⟨s.inner.1,(he _).mpr ⟨s.inner.2,(s.ne hp).symm⟩⟩,fun x hx =>
      s.unique x ⟨hx.1,((he _).mp hx.2).1⟩⟩
  obtain ⟨l,x,hx,hf⟩ := s'.another H C' (show Exclusive G c (insert u (K.erase d)) h j q
    from ⟨hq.1,(he _).mpr ⟨hq.2,pq⟩⟩)
  have hl : j ≠ l := (show ∀ a b : Fin 7, Far a b → a ≠ b by unfold Far; decide) j l hf
  obtain ⟨hx',xn⟩ := (he x).mp hx.2
  rcases s.priv_cases H C hp hq ij hx' with e | e | e
  · exact s.inner.1.2 l (e ▸ hx.1.2)
  · exact xn e
  subst x
  exact hl (C.rim_unique H hq.1 hx.1)

end G7
