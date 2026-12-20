import GPartnerLoss

namespace G7
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h t d u p q x y z : V} {i j : Fin 7}


namespace Both
variable (B : Both G c K h t p q) (C : Clean G c K) (H : Hyp G)
include B C H

theorem partner :
    ∃ d u a b, DoubleContact G c K d u 2 5 a b ∧ G.Adj u t := by
  obtain ⟨d,dm,ne,hn⟩ := B.tri_lost C H
  have loss (x : V) (hx : Priv G K d x) :
      G.Adj t x ∨ G.Adj (c 0) x ∨ G.Adj (c 2) x ∨ G.Adj (c 5) x := by
    by_contra! no
    apply hn
    refine ⟨x,hx.1,fun a ma ax => ?_⟩
    rcases (tri_mem (C.ext B.mem).1).mp ma with rfl | rfl | rfl | rfl | ⟨_,am⟩
    · exact (no.2.1 ax).elim
    · exact (no.1 ax).elim
    · exact (no.2.2.1 ax).elim
    · exact (no.2.2.2 ax).elim
    exact hx.2 am ax
  have innerAdj (x : V) (hx : InnerPriv G c K d x) : G.Adj t x :=
    (loss x hx.2).resolve_right fun he =>
      he.elim (hx.1.2 0) (fun e => e.elim (hx.1.2 2) (hx.1.2 5))
  obtain ⟨u,hu⟩ := C.inner_exists H dm
  have tu := innerAdj u hu
  have dt : d ≠ t := fun e => privOff C.ind B.mem B.inner.2 (e ▸ dm)
  have sd : Sole G c K d u := ⟨dm,hu,fun x hx => by
    by_contra n
    exact H.girth.no4 hx.2.1 (innerAdj x hx).symm tu hu.2.1.symm dt n⟩
  have labels (k : Fin 7) (a : V) (ha : Exclusive G c K d k a) :
      k=0 ∨ k=2 ∨ k=5 := by
    rcases loss a ha.2 with e | e | e | e
    · exact (H.girth.no4 ha.2.1 e.symm tu hu.2.1.symm dt (sd.ne ha)).elim
    · exact .inl (C.rim_unique H ha.1 ⟨ha.1.1,e⟩)
    · exact .inr (.inl (C.rim_unique H ha.1 ⟨ha.1.1,e⟩))
    exact .inr (.inr (C.rim_unique H ha.1 ⟨ha.1.1,e⟩))
  obtain ⟨i,a,ha⟩ : ∃ i a, Exclusive G c K d i a := by
    by_contra! nb
    have he : ∀ x, Priv G (pair c K 5) h x → x=t := by
      intro x hx
      rcases (C.priv_pair H B.mem 5 x).mp hx with e | ⟨l,hl,e0,e3⟩
      · exact B.unique _ e
      rcases C.two_contacts H B.mem B.left B.right (by decide) hl.1 hl.2.1 with e | e
      · subst x
        exact (e0 (C.rim_unique H hl.1 B.left.1)).elim
      subst x
      exact (e3 (C.rim_unique H hl.1 B.right.1)).elim
    have hd : ∀ x, Priv G (pair c K 5) d x → x=u := by
      intro x hx
      rcases (C.priv_pair H dm 5 x).mp hx with e | ⟨l,hl,_⟩
      · exact sd.unique _ e
      exact (nb l x hl).elim
    have dm' : d ∈ pair c K 5 := pair_mem.mpr (.inr (.inr dm))
    have hm' : h ∈ pair c K 5 := pair_mem.mpr (.inr (.inr B.mem))
    have ht := (C.priv_pair H B.mem 5 t).mpr (.inl B.inner)
    have hdu := (C.priv_pair H dm 5 u).mpr (.inl hu)
    have br := (singleSwap H (C.rotate H 5) dm' hdu hd).1
    obtain ⟨x,hx⟩ := br.priv (mem_insert_of_mem (mem_erase.mpr ⟨ne.symm,hm'⟩))
    obtain ⟨hx',xt⟩ := (singleEffect H (C.rotate H 5) hm' ht dm' ne hdu tu x).mp hx
    exact xt (he x hx')
  obtain ⟨j,b,hb,hf⟩ := sd.another H C ha
  have pairs : i=2 ∧ j=5 ∨ i=5 ∧ j=2 :=
    (show ∀ i j : Fin 7, i=0 ∨ i=2 ∨ i=5 → j=0 ∨ j=2 ∨ j=5 → Far i j →
      i=2 ∧ j=5 ∨ i=5 ∧ j=2 by unfold Far; decide)
        i j (labels i a ha) (labels j b hb) hf
  rcases pairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨d,u,a,b,sd.double C H ha hb,tu.symm⟩
  exact ⟨d,u,b,a,sd.double C H hb ha,tu.symm⟩

end Both
end
end G7
