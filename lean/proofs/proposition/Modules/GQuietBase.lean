import GNeutral
import GFiveBase

namespace G7
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h t d u p q x y z : V} {i j : Fin 7}


structure Both (G : SimpleGraph V) (c : Fin 7 → V) (K : Finset V) (h t p q : V)
    : Prop extends Sole G c K h t where
  left : Exclusive G c K h 0 p
  right : Exclusive G c K h 3 q

def four (c : Fin 7 → V) (K : Finset V) (h p q : V) :=
  insert p (insert q (insert (c 1) (insert (c 6) (K.erase h))))

omit [Fintype V] in
theorem four_mem : x ∈ four c K h p q ↔
    x=p ∨ x=q ∨ x=c 1 ∨ x=c 6 ∨ x≠h ∧ x∈K := by
  simp only [four,mem_insert,mem_erase]

namespace Both
variable (B : Both G c K h t p q) (C : Clean G c K) (H : Hyp G)
include B C H

theorem diff : p ≠ q := by
  intro e
  have r := B.right.1
  rw [← e] at r
  exact (show (0:Fin 7) ≠ 3 by decide) (C.rim_unique H B.left.1 r)

theorem larger : (pair c K 0).card < (four c K h p q).card := by
  let F := K.erase h
  have h6 : c 6 ∉ F := fun m => C.disjoint _ (mem_erase.mp m).2
  have h1 : c 1 ∉ insert (c 6) F := by
    intro m
    rcases mem_insert.mp m with e | m
    · exact C.inj.ne (show (1 : Fin 7) ≠ 6 by decide) e
    exact C.disjoint _ (mem_erase.mp m).2
  have hq : q ∉ insert (c 1) (insert (c 6) F) := by
    intro m
    simp only [mem_insert] at m
    exact m.elim (B.right.1.1 _) (fun h => h.elim (B.right.1.1 _)
      (fun m => C.rim_off B.right.1 (mem_erase.mp m).2))
  have hp : p ∉ insert q (insert (c 1) (insert (c 6) F)) := by
    intro m
    simp only [mem_insert] at m
    rcases m with e | e | e | m
    · exact B.diff C H e
    · exact B.left.1.1 _ e
    · exact B.left.1.1 _ e
    exact C.rim_off B.left.1 (mem_erase.mp m).2
  rw [C.pairCard, four,card_insert_of_notMem hp,card_insert_of_notMem hq,
    card_insert_of_notMem h1,card_insert_of_notMem h6]
  have e := card_erase_add_one B.mem
  unfold F at *
  omega

theorem ind : Ind G (four c K h p q) := by
  have no {i : Fin 7} {a : V} (ex : Exclusive G c K h i a)
      (n1 : i≠1) (n6 : i≠6) : ∀ b ∈ insert (c 1) (insert (c 6) (K.erase h)), ¬ G.Adj a b := by
    intro b bm ab
    simp only [mem_insert,mem_erase] at bm
    rcases bm with rfl | rfl | ⟨ne,m⟩
    · exact n1 (C.rim_unique H ex.1 ⟨ex.1.1,ab.symm⟩)
    · exact n6 (C.rim_unique H ex.1 ⟨ex.1.1,ab.symm⟩)
    exact ne (ex.2.2 m ab.symm)
  unfold four
  apply ind_cons
  · apply ind_cons _ (no B.right (by decide) (by decide))
    apply ind_cons
    · exact ind_cons (fun _ _ ha hb => C.ind (mem_erase.mp ha).2 (mem_erase.mp hb).2)
        (fun _ m => (C.ext (mem_erase.mp m).2).2 6)
    · intro x m
      rcases mem_insert.mp m with rfl | m
      · rw [C.edge]
        unfold Link
        decide
      exact (C.ext (mem_erase.mp m).2).2 1
  · intro x m
    rcases mem_insert.mp m with rfl | m
    · exact C.rim_ind H B.left.1 B.right.1
    exact no B.left (by decide) (by decide) _ m

end Both
end
end G7
