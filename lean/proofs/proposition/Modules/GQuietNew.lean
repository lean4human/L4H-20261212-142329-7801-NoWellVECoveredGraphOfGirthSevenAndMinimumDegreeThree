import GQuietVE

namespace G7
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h t d u p q x y z : V} {i j : Fin 7}


namespace Both
variable (B : Both G c K h t p q) (C : Clean G c K) (H : Hyp G)
include B C H

theorem witness_p (hz : Outside G c z) (nh : ¬ Hit G K z) (pz : G.Adj p z) :
    Priv G (four c K h p q) p z := by
  refine ⟨pz,fun a ma az => ?_⟩
  rcases four_mem.mp ma with e | e | e | e | ⟨_,ak⟩
  · exact e
  · subst a
    have hn : h ≠ z := fun e => nh (.inl (e ▸ B.mem))
    exact (H.girth.no4 B.left.2.1 pz az.symm B.right.2.1.symm hn (B.diff C H)).elim
  · subst a
    exact (hz.2 1 az).elim
  · subst a
    exact (hz.2 6 az).elim
  exact (nh (.inr ⟨a,ak,az.symm⟩)).elim

theorem witness_ring (hi : i=2 ∨ i=3 ∨ i=5) (ax : G.Adj x (c i))
    (hx : x=q ∨ x=c 1 ∨ x=c 6) : Priv G (four c K h p q) x (c i) := by
  have uq (a : V) (ha : a ∈ four c K h p q) (adj : G.Adj a (c i)) :
      (a=q ∧ i=3) ∨ (a=c 1 ∧ i=2) ∨ (a=c 6 ∧ i=5) := by
    rcases four_mem.mp ha with e | e | e | e | ⟨_,ak⟩
    · subst a
      have e := C.rim_unique H B.left.1 (show Rim G c i p from ⟨B.left.1.1,adj.symm⟩)
      rcases hi with rfl | rfl | rfl <;> contradiction
    · subst a
      exact .inl ⟨rfl,C.rim_unique H (show Rim G c i q from ⟨B.right.1.1,adj.symm⟩) B.right.1⟩
    · subst a
      exact .inr (.inl ⟨rfl,(show ∀ j : Fin 7, j=2 ∨ j=3 ∨ j=5 → Link 1 j → j=2 by
        unfold Link
        decide) i hi ((C.edge _ _).mp adj)⟩)
    · subst a
      exact .inr (.inr ⟨rfl,(show ∀ j : Fin 7, j=2 ∨ j=3 ∨ j=5 → Link 6 j → j=5 by
        unfold Link
        decide) i hi ((C.edge _ _).mp adj)⟩)
    exact ((C.ext ak).2 i adj.symm).elim
  have mx : x ∈ four c K h p q := four_mem.mpr (by tauto)
  refine ⟨ax,fun a ha ae => ?_⟩
  have h1 := uq x mx ax
  have h2 := uq a ha ae
  grind

theorem fresh (hz : Outside G c z) (nh : ¬ Hit G K z) (pz : G.Adj p z)
    (m : x ∈ four c K h p q) (new : x=h ∨ x ∉ K) :
    ∃ a, Priv G (four c K h p q) x a := by
  rcases four_mem.mp m with e | e | e | e | ⟨ne,xm⟩
  · subst x
    exact ⟨z,B.witness_p C H hz nh pz⟩
  · subst x
    exact ⟨c 3,B.witness_ring C H (.inr (.inl rfl)) B.right.1.2.symm (.inl rfl)⟩
  · subst x
    exact ⟨c 2,B.witness_ring C H (.inl rfl) ((C.edge _ _).mpr (.inl rfl)) (.inr (.inl rfl))⟩
  · subst x
    exact ⟨c 5,B.witness_ring C H (.inr (.inr rfl)) ((C.edge _ _).mpr (.inr rfl)) (.inr (.inr rfl))⟩
  exact ((new.resolve_left ne) xm).elim

end Both
end
end G7
