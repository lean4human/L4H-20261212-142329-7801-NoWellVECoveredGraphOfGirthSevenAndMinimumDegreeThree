import GQuiet
import GFive

namespace G7
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h t d u p q x y z : V} {i j : Fin 7}


def triSet (c : Fin 7 → V) (K : Finset V) (h t : V) :=
  insert (c 0) (insert t ((pair c K 0).erase h))

omit [Fintype V] in
theorem tri_mem (hh : Off c h) :
    x ∈ triSet c K h t ↔ x=c 0 ∨ x=t ∨ x=c 2 ∨ x=c 5 ∨ (x ≠ h ∧ x ∈ K) := by
  have hn := hh 2
  have hm := hh 5
  simp only [triSet,mem_insert,mem_erase,pair_zero]
  grind

namespace Both
variable (B : Both G c K h t p q) (C : Clean G c K) (H : Hyp G)
include B C

theorem tri_ind : Ind G (triSet c K h t) := by
  have he : Outside G c t := B.inner.1
  apply ind_cons
  · apply ind_cons (fun _ _ ha hb => C.best.ind (mem_erase.mp ha).2 (mem_erase.mp hb).2)
    intro a ha e
    obtain ⟨hn,hm⟩ := mem_erase.mp ha
    rcases pair_zero.mp hm with rfl | rfl | m
    · exact he.2 2 e.symm
    · exact he.2 5 e.symm
    exact hn (B.inner.2.2 m e.symm)
  · intro a ma ha
    rcases mem_insert.mp ma with rfl | m
    · exact he.2 0 ha
    exact (C.hit_ring 0 0).mp (.inr ⟨_,(mem_erase.mp m).2,ha⟩) rfl

theorem tri_large : (pair c K 0).card < (triSet c K h t).card := by
  have no : t ∉ pair c K 0 := fun ht => C.best.ind (C.sub B.mem) ht B.inner.2.1
  have h0 : c 0 ∉ insert t ((pair c K 0).erase h) := by
    intro m
    rcases mem_insert.mp m with e | m
    · exact B.inner.1.1 0 e.symm
    exact (C.hit_ring 0 0).mp (.inl (mem_erase.mp m).2) rfl
  rw [triSet,card_insert_of_notMem h0,card_insert_of_notMem
    (fun e => no (mem_erase.mp e).2),card_erase_add_one (C.sub B.mem)]
  exact Nat.lt_succ_self _

theorem tri_cover (i : Fin 7) : Hit G (triSet c K h t) (c i) := by
  by_cases e : i = 0
  · subst i
    exact .inl ((tri_mem (C.ext B.mem).1).mpr (.inl rfl))
  rcases (C.hit_ring 0 i).mpr e with m | ⟨a,m,ha⟩
  · exact .inl (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
      ⟨((C.ext B.mem).1 i).symm,m⟩)))
  · have hn : a ≠ h := by
      rintro rfl
      exact (C.ext B.mem).2 i ha
    exact .inr ⟨a,mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hn,m⟩)),ha⟩

include H

theorem tri_loss (hn : ¬ Hit G (triSet c K h t) x) :
    x=q ∨ Outside G c x ∧ ¬ Hit G K x := by
  have ho : Off c x := fun i e => hn (e.symm ▸ B.tri_cover C i)
  by_cases hx : Hit G K x
  · have pr : Priv G (pair c K 0) h x := lostPriv
      (fun _ m => mem_insert_of_mem (mem_insert_of_mem m))
      (.inr ⟨t,mem_insert_of_mem (mem_insert_self ..),B.inner.2.1⟩)
      ((C.off_hit 0 ho).mpr hx) hn
    rcases B.toSole.priv_cases H C B.left B.right (by decide)
      (show Priv G K h x from ⟨pr.1,fun _ hm => pr.2 (C.sub hm)⟩) with e | e | e
    · subst x
      exact (hn (.inl (mem_insert_of_mem (mem_insert_self ..)))).elim
    · subst x
      exact (hn (.inr ⟨c 0,mem_insert_self ..,B.left.1.2.symm⟩)).elim
    exact .inl e
  exact .inr ⟨C.boundary_hit hx ho,hx⟩

theorem tri_good : Good G (triSet c K h t) := by
  refine ⟨B.tri_ind C,?_⟩
  intro a b ab
  by_contra! hn
  rcases B.tri_loss C H hn.1 with rfl | ⟨oa,na⟩ <;>
    rcases B.tri_loss C H hn.2 with rfl | ⟨ob,nb⟩
  · exact ab.ne rfl
  · exact B.toSole.quiet_ex C H B.right ob nb ab
  · exact B.toSole.quiet_ex C H B.right oa na ab.symm
  exact (C.best.ve ab).elim (C.ext_unhit na oa.1) (C.ext_unhit nb ob.1)

end Both
end
end G7
