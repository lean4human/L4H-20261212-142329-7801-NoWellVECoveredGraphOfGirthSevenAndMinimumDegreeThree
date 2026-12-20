import GExcludeReduce

namespace G7
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h d t p x y q : V} {i j : Fin 7}

namespace Exclude

variable (H : Hyp G)
include H

theorem effect (C : Clean G c K) (hh : h ∈ K) (hp : Exclusive G c K h 0 p) :
    ∃ j, ∀ x, Priv G (pair c K j) h x ↔ Priv G (pair c K 0) h x ∧ x ≠ p := by
  obtain ⟨j,h0,hj⟩ : ∃ j, c 0 ∈ pair c K j ∧
      ∀ i x, Rim G c i x → G.Adj h x → i = j+2 ∨ i = j+5 → x = p := by
    by_cases hf : ∃ y, Rim G c 4 y ∧ G.Adj h y
    · obtain ⟨y,hy,ey⟩ := hf
      refine ⟨5,pair_mem.mpr (.inl rfl),?_⟩
      intro i x hx ex hi
      rcases hi with rfl | rfl
      · exact C.contact_unique H (C.ext hh) hx hp.1 ex hp.2.1
      · exact False.elim ((show ¬ ((5+5 : Fin 7) = 4 ∨ Far (5+5) 4) by unfold Far; decide)
          (C.contact_far H (C.ext hh) hx hy ex ey))
    · refine ⟨2,pair_mem.mpr (.inr (.inl rfl)),?_⟩
      intro i x hx ex hi
      rcases hi with rfl | rfl
      · exact (hf ⟨x,hx,ex⟩).elim
      · exact C.contact_unique H (C.ext hh) hx hp.1 ex hp.2.1
  refine ⟨j,fun x => ⟨?_,?_⟩⟩
  · intro hx
    refine ⟨C.priv0 H hh (C.priv_ex H hh hp) hp.1.2.symm hx,?_⟩
    rintro rfl
    exact (C.ext hh).1 0 (hx.2 h0 hp.1.2).symm
  · rintro ⟨hx,ne⟩
    apply (C.priv_pair H hh j x).mpr
    rcases (C.priv_pair H hh 0 x).mp hx with hr | ⟨i,hi,_⟩
    · exact .inl hr
    · exact .inr ⟨i,hi,fun e => ne (hj i x hi.1 hx.1 (.inl e)),
        fun e => ne (hj i x hi.1 hx.1 (.inr e))⟩

theorem active_turn (C : Clean G c K) (hh : h ∈ K) (hp : Exclusive G c K h 0 p)
    (hx : Priv G (pair c K 0) h x) (ne : x ≠ p) (ax : Active G (pair c K 0) x)
    (j : Fin 7) : Active G (pair c K j) x := by
  obtain ⟨z,xz,hz⟩ := ax
  have oz : Off c z := by
    rintro l rfl
    have h0 : l = 0 := Classical.byContradiction fun hl => hz ((C.hit_ring 0 l).mpr hl)
    subst l
    have ox : Off c x := by
      rintro i rfl
      exact (C.ext hh).2 i hx.1.symm
    exact ne (C.contact_unique H (C.ext hh) ⟨ox,xz.symm⟩ hp.1 hx.1 hp.2.1)
  exact ⟨z,xz,fun e => hz ((C.off_hit 0 oz).mpr ((C.off_hit j oz).mp e))⟩

variable (hs : NoSolo G)
include hs

theorem second_inner (C : Clean G c K) (hh : h ∈ K) (hp : Exclusive G c K h 0 p)
    (x : V) : ∃ y, InnerPriv G c K h y ∧ y ≠ x := by
  by_contra! hu
  obtain ⟨a,ha⟩ := C.inner_exists H hh
  exact hs C (show Sole G c K h x from ⟨hh,hu a ha ▸ ha,hu⟩) hp

end Exclude
end G7
