import GObserveEnd
import GContact

namespace G7
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h t p x : V} {i : Fin 7}

structure Sole (G : SimpleGraph V) (c : Fin 7 → V) (K : Finset V) (h t : V) : Prop where
  mem : h ∈ K
  inner : InnerPriv G c K h t
  unique : ∀ x, InnerPriv G c K h x → x = t

theorem Clean.priv_ex (C : Clean G c K) (H : Hyp G)
    (hh : h ∈ K) (hp : Exclusive G c K h 0 p) : Priv G (pair c K 0) h p :=
  (C.priv_pair H hh 0 p).mpr (.inr ⟨0,hp,by decide,by decide⟩)

theorem Clean.active_ex (C : Clean G c K)
    (hp : Exclusive G c K h 0 p) : Active G (pair c K 0) p :=
  ⟨c 0,hp.1.2.symm,fun e => (C.hit_ring 0 0).mp e rfl⟩

omit [Fintype V] in
theorem Sole.ne (s : Sole G c K h t) (hp : Exclusive G c K h i p) : p ≠ t :=
  fun e => s.inner.1.2 i (e ▸ hp.1.2)

theorem Sole.other (s : Sole G c K h t) (H : Hyp G) (C : Clean G c K)
    (hp : Exclusive G c K h 0 p) :
    ∃ i x, Exclusive G c K h i x ∧ Far 0 i := by
  by_contra! hn
  have ht := (C.priv_pair H s.mem 0 t).mpr (.inl s.inner)
  have p0 := C.priv_ex H s.mem hp
  have allp : ∀ x, Priv G (pair c K 0) h x → x=p ∨ x=t := by
    intro x hx
    rcases (C.priv_pair H s.mem 0 x).mp hx with he | ⟨i,hi,_⟩
    · exact .inr (s.unique _ he)
    have e : (0 : Fin 7) = i :=
      (C.contact_far H (C.ext s.mem) hp.1 hi.1 hp.2.1 hi.2.1).resolve_right (hn i x hi)
    subst i
    exact .inl (C.contact_unique H (C.ext s.mem) hi.1 hp.1 hi.2.1 hp.2.1)
  obtain ⟨ha,hb⟩ := twoInactive H C.best (C.sub s.mem) p0 ht (s.ne hp) allp (C.active_ex hp)
  apply C.observe H s.mem p0 hp.1.2.symm
  · intro x hx ac
    rcases allp _ hx with e | e
    · exact e
    exact (ha (e ▸ ac)).elim
  · intro x hx ne
    exact ((allp _ hx).resolve_left ne).symm ▸ hb

theorem Sole.quiet (s : Sole G c K h t) (H : Hyp G) (C : Clean G c K)
    (hx : Outside G c x) (hn : ¬ Hit G K x) : ¬ G.Adj t x := by
  obtain ⟨j,hj⟩ := C.select_contacts H s.mem
  have allp : ∀ y, Priv G (pair c K j) h y → y = t := by
    intro y hy
    rcases (C.priv_pair H s.mem j y).mp hy with hi | ⟨k,hk,h₁,h₂⟩
    · exact s.unique _ hi
    exact ((hj k y hk.1 hk.2.1).elim h₁ h₂).elim
  have h := singleSwap H (C.rotate H j) (pair_mem.mpr (.inr (.inr s.mem)))
    ((C.priv_pair H s.mem j t).mpr (.inl s.inner)) allp
  exact fun e => h.2.2 ⟨x,e,fun hit => hn ((C.off_hit j hx.1).mp hit)⟩

end G7
