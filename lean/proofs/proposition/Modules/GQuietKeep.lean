import GQuietVE

namespace G7
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h t d p q : V}

theorem Both.keep (B : Both G c K h t p q) (C : Clean G c K) (H : Hyp G)
    (hd : d ∈ K) (ne : d ≠ h) : ∃ x, Priv G (four c K h p q) d x := by
  by_contra lost
  have missing : ∀ x, Priv G K d x →
      G.Adj p x ∨ G.Adj q x ∨ G.Adj (c 1) x ∨ G.Adj (c 6) x := by
    intro x hx
    by_contra! none
    apply lost
    refine ⟨x,hx.1,?_⟩
    intro a ma ax
    rcases four_mem.mp ma with rfl | rfl | rfl | rfl | m
    · exact (none.1 ax).elim
    · exact (none.2.1 ax).elim
    · exact (none.2.2.1 ax).elim
    · exact (none.2.2.2 ax).elim
    exact hx.2 m.2 ax
  have touch : ∀ x, InnerPriv G c K d x → G.Adj p x ∨ G.Adj q x := by
    intro x hx
    rcases missing x hx.2 with a | a | a | a
    · exact .inl a
    · exact .inr a
    · exact (hx.1.2 1 a).elim
    exact (hx.1.2 6 a).elim
  obtain ⟨u,hu⟩ := C.inner_exists H hd
  have unique : ∀ x, InnerPriv G c K d x → x = u := by
    intro x hx
    have witness : ∀ y, InnerPriv G c K d y → ∃ a, Priv G K h a ∧ G.Adj a y := by
      intro y hy
      rcases touch y hy with py | qy
      · exact ⟨p,B.left.2,py⟩
      exact ⟨q,B.right.2,qy⟩
    obtain ⟨a,ha,ax⟩ := witness x hx
    obtain ⟨b,hb,bu⟩ := witness u hu
    exact C.rim_collision H B.mem hd ha hb hx.2 hu.2 ax bu
  have sd : Sole G c K d u := ⟨hd,hu,unique⟩
  have labels : ∀ k a, Exclusive G c K d k a → k=1 ∨ k=6 := by
    intro k a ea
    rcases missing a ea.2 with pa | qa | aa | aa
    · exact (C.rim_ind H B.left.1 ea.1 pa).elim
    · exact (C.rim_ind H B.right.1 ea.1 qa).elim
    · exact .inl (C.rim_unique H ea.1 ⟨ea.1.1,aa⟩)
    exact .inr (C.rim_unique H ea.1 ⟨ea.1.1,aa⟩)
  have pure : ∀ k a, ¬ Exclusive G c K d k a := by
    intro k a ea
    rcases labels k a ea with rfl | rfl
    · exact (show ¬ Far 1 6 by unfold Far; decide) (sd.label_far H C ea labels)
    exact (show ¬ Far 6 1 by unfold Far; decide)
      (sd.label_far H C ea (fun i y ey => (labels i y ey).symm))
  rcases touch u hu with pu | qu
  · exact B.toSole.noPure H C B.left B.right (by decide) sd ne pu pure
  exact B.toSole.noPure H C B.right B.left (by decide) sd ne qu pure

end G7
