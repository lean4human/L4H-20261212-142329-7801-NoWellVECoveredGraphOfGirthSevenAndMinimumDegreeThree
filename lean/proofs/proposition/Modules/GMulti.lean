import GMultiSupport
import GMin

namespace G7.Multi
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {D K : Finset V} {h p q d t y : V} {c : Fin 7 → V}

theorem shrink (H : Hyp G) (hex : NoneEx G) (C : Clean G c K)
    (hh : h ∈ K) (hy : G.Adj h y)
    (hp : Priv G (pair c K 0) h p) (ap : Active G (pair c K 0) p)
    (hq : Priv G (pair c K 0) h q) (pq : p ≠ q)
    (uniq : ∀ x, Priv G (pair c K 0) h x → Active G (pair c K 0) x → x = p)
    (nb : ¬ Blocked G (pair c K 0) h q) :
    ∃ L, Clean G c L ∧ (supp G L y).card < (supp G K y).card := by
  obtain ⟨z,pz,hz⟩ := ap
  have hm := C.sub hh
  have he : ∀ x, Priv G (pair c K 0) h x → x = p ∨ x = q := by
    by_contra more
    obtain ⟨c',K',C',_,_,hh',h'⟩ :=
      forceCleanMore H C.best hm hp hq pq pz hz uniq nb more
    exact hex C' hh' h'
  have B := (activeSwap H C.best hm hp hq pq he pz hz).1
  refine ⟨_,C.swap_clean hh (outside H hex C hh hp) (fun _ _ ex => hex C hh ex) B,?_⟩
  have ny : ¬G.Adj p y := fun e => H.girth.no3 hp.1 e hy.symm
  apply card_lt_card
  refine ⟨sub_supp h ny,?_⟩
  intro sub
  have hs := sub (show h ∈ supp G K y from mem_filter.mpr ⟨hh,hy⟩)
  rcases mem_insert.mp (mem_filter.mp hs).1 with eq|h'
  · exact hp.1.ne eq
  · exact (mem_erase.mp h').1 rfl

theorem no_clean (H : Hyp G) (hex : NoneEx G) (C : Clean G c K) : False := by
  obtain ⟨y,ry⟩ := rim0 H C
  let T := univ.filter fun L => Clean G c L
  have ne : T.Nonempty := ⟨K,mem_filter.mpr ⟨mem_univ _,C⟩⟩
  obtain ⟨L,hl,hmin⟩ := exists_min_image T (fun M => (supp G M y).card) ne
  have C' : Clean G c L := (mem_filter.mp hl).2
  obtain ⟨h,hh,hy,p,hp,ap⟩ := active_contact H hex C' ry
  let m := (supp G L y).card
  have hd : Cond G c y h m (pair c L 0) := ⟨L,C',hh,le_rfl,rfl⟩
  obtain ⟨S,hs,_,_,x,q,hx,ax,hq,xq,uniq,nb⟩ :=
    minimize H _ (stable_cond H hex ry hy m) hd C'.best (C'.sub hh) hp ap
  obtain ⟨M,CM,hm,le,rfl⟩ := hs
  obtain ⟨N,CN,lt⟩ := shrink H hex CM hm hy hx ax hq xq uniq nb
  exact (not_lt_of_ge (hmin N (mem_filter.mpr ⟨mem_univ _,CN⟩))) (lt_of_lt_of_le lt le)

theorem no_active (H : Hyp G) (hex : NoneEx G) (B : Best G D)
    (hh : h ∈ D) (hp : Priv G D h p) : ¬ Active G D p := by
  intro ap
  have stable : Stable G (fun _ => True) h := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _
    trivial
  obtain ⟨S,_,BS,hm,x,q,hx,⟨z,xz,hz⟩,hq,xq,uniq,nb⟩ :=
    minimize H _ stable trivial B hh hp ap
  obtain ⟨c,K,C,_,_⟩ := forceClean H BS hm hx hq xq xz hz uniq nb
  exact no_clean H hex C

end
end G7.Multi

namespace G7

theorem eff_of_no_exclusive {V : Type} [Fintype V] {G : SimpleGraph V} (H : Hyp G)
    (hex : ∀ {c K h i p}, Clean G c K → h ∈ K → Exclusive G c K h i p → False) :
    ∃ D, Eff G D := by
  obtain ⟨D,B⟩ := best_exists G
  exact ⟨D,efficient H B.toMin (fun _ hh _ hp => Multi.no_active H @hex B hh hp)⟩

end G7
