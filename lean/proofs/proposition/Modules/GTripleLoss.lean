import GTripleInd

namespace G7
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h d p q t u x : V} {i : Fin 7}

structure Obstruction (G : SimpleGraph V) (c : Fin 7 → V) (K : Finset V)
    (h d p q t u : V) : Prop where
  clean : Clean G c K
  hm : h ∈ K
  dm : d ∈ K
  ne : d ≠ h
  hp : Priv G (pair c K 0) h p
  pz : G.Adj p (c 0)
  hq : Priv G (pair c K 0) h q
  act : ∀ x, Priv G (pair c K 0) h x → Active G (pair c K 0) x → x = p
  qn : p ≠ q
  dt : Priv G (pair c K 0) d t
  zt : G.Adj (c 0) t
  only : ∀ x, Priv G (pair c K 0) d x → x = t ∨ x = u
  qu : G.Adj q u

namespace Obstruction
variable (O : Obstruction G c K h d p q t u)
include O

theorem leftover (H0 : Hyp G) (hx : Off c x) (hit : Hit G (pair c K 0) x)
    (nh : ¬ Hit G (triple K h d q (c 0) (c i)) x) :
    x=d ∨ (Priv G (pair c K 0) h x ∧ ¬ Active G (pair c K 0) x) := by
  have rem : ∀ a ∈ K, a ≠ h → a ≠ d → a ∈ triple K h d q (c 0) (c i) :=
    fun a ha ah ad => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨ad,mem_erase.mpr ⟨ah,ha⟩⟩)))
  have mq : q ∈ triple K h d q (c 0) (c i) := mem_insert_self ..
  have mz : c 0 ∈ triple K h d q (c 0) (c i) := mem_insert_of_mem (mem_insert_self ..)
  rcases (O.clean.off_hit 0 hx).mp hit with xm | ⟨a,am,xa⟩
  · by_cases e : x = d
    · exact .inl e
    by_cases f : x = h
    · subst x
      exact (nh (.inr ⟨q,mq,O.hq.1⟩)).elim
    exact (nh (.inl (rem _ xm f e))).elim
  have key : ∀ b ∈ K, G.Adj b x → b=h ∨ b=d := by
    intro b bm bx
    by_cases bh : b=h
    · exact .inl bh
    by_cases bd : b=d
    · exact .inr bd
    exact (nh (.inr ⟨b,rem b bm bh bd,bx.symm⟩)).elim
  have Haux : ∀ (H : Hyp G), x=d ∨
      (Priv G (pair c K 0) h x ∧ ¬ Active G (pair c K 0) x) := by
    intro H
    rcases key a am xa.symm with e | e <;> subst a
    · have pr : Priv G (pair c K 0) h x := by
        refine ⟨xa.symm,fun b bm bx => ?_⟩
        rcases pair_zero.mp bm with rfl | rfl | byk
        · exact (O.clean.avoidOld H O.hm O.hp O.pz xa.symm (.inl rfl) bx).elim
        · exact (O.clean.avoidOld H O.hm O.hp O.pz xa.symm (.inr rfl) bx).elim
        rcases key b byk bx with e | e
        · exact e
        subst b
        exact (O.clean.noShared H O.hm O.dm O.ne O.hp O.pz O.dt O.zt xa.symm bx).elim
      exact .inr ⟨pr,fun ac => nh (.inr ⟨_,mz,(O.act _ pr ac).symm ▸ O.pz⟩)⟩
    · have pr : Priv G (pair c K 0) d x := by
        refine ⟨xa.symm,fun b bm bx => ?_⟩
        rcases pair_zero.mp bm with rfl | rfl | byk
        · exact (O.clean.avoidOld H O.dm O.dt O.zt.symm xa.symm (.inl rfl) bx).elim
        · exact (O.clean.avoidOld H O.dm O.dt O.zt.symm xa.symm (.inr rfl) bx).elim
        rcases key b byk bx with e | e
        · subst b
          exact (O.clean.noShared H O.hm O.dm O.ne O.hp O.pz O.dt O.zt bx xa.symm).elim
        exact e
      rcases O.only _ pr with rfl | rfl
      · exact (nh (.inr ⟨_,mz,O.zt.symm⟩)).elim
      exact (nh (.inr ⟨_,mq,O.qu.symm⟩)).elim
  exact Haux H0

end Obstruction
end
end G7
