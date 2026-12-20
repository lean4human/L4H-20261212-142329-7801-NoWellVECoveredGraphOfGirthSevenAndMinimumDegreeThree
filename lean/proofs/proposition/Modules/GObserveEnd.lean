import GObserve

namespace G7
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h p q x : V} {i j : Fin 7}

theorem Clean.priv0 (C : Clean G c K) (H : Hyp G) (hh : h ∈ K)
    (hp : Priv G (pair c K 0) h p) (hp0 : G.Adj p (c 0))
    (hx : Priv G (pair c K i) h x) : Priv G (pair c K 0) h x := by
  refine ⟨hx.1,fun d dm dx => ?_⟩
  rcases pair_zero.mp dm with e | e | hd
  · subst d
    exact (C.avoidOld H hh hp hp0 hx.1 (.inl rfl) dx).elim
  · subst d
    exact (C.avoidOld H hh hp hp0 hx.1 (.inr rfl) dx).elim
  exact hx.2 (pair_mem.mpr (.inr (.inr hd))) dx

theorem Clean.noOpp (C : Clean G c K) (H : Hyp G) (hh : h ∈ K)
    (hp : Priv G (pair c K 0) h p) (hp0 : G.Adj p (c 0))
    (hq : Rim G c j q) (hj : j=3 ∨ j=4)
    (he : ∀ x, Priv G (pair c K 0) h x → x=p ∨ x=q) : False := by
  obtain ⟨k,hk,hk'⟩ : ∃ k : Fin 7, c 0 ∈ pair c K k ∧ c j ∈ pair c K k := by
    rcases hj with rfl | rfl
    · exact ⟨5,pair_mem.mpr (.inl rfl),pair_mem.mpr (.inr (.inl rfl))⟩
    exact ⟨2,pair_mem.mpr (.inr (.inl rfl)),pair_mem.mpr (.inl rfl)⟩
  obtain ⟨x,hx⟩ := (C.rotate H k).priv
    (show h ∈ pair c K k from pair_mem.mpr (.inr (.inr hh)))
  rcases he x (C.priv0 H hh hp hp0 hx) with e | e
  · subst x
    exact (C.ext hh).1 0 (hx.2 hk hp0.symm).symm
  subst x
  exact (C.ext hh).1 j (hx.2 hk' hq.2).symm

theorem Clean.observe (C : Clean G c K) (H : Hyp G) (hh : h ∈ K)
    (hp : Priv G (pair c K 0) h p) (hp0 : G.Adj p (c 0))
    (ha : ∀ x, Priv G (pair c K 0) h x → Active G (pair c K 0) x → x = p)
    (nb : ∀ x, Priv G (pair c K 0) h x → x ≠ p → ¬ Blocked G (pair c K 0) h x) :
    False := by
  obtain ⟨q,hq,qn⟩ : ∃ q, Priv G (pair c K 0) h q ∧ q ≠ p := by
    by_contra! hn
    exact (singleSwap H C.best (C.sub hh) hp hn).2.2
      ⟨_,hp0,fun e => (C.hit_ring 0 0).mp e rfl⟩
  obtain ⟨j,hj,hqj⟩ := C.opposite_contact H hh hp hp0 hq qn.symm ha (nb q hq qn)
  apply C.noOpp H hh hp hp0 hqj hj
  intro x hx
  by_cases xp : x=p
  · exact .inl xp
  obtain ⟨i,hi,hxi⟩ := C.opposite_contact H hh hp hp0 hx (Ne.symm xp) ha (nb x hx xp)
  exact .inr (C.opposite_unique H hh hi hj hxi hqj hx.1 hq.1)

end G7
