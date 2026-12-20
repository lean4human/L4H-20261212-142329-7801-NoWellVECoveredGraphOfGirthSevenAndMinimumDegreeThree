import GOne
import GContactShift

namespace G7
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h d t p x : V} {i : Fin 7}

theorem Clean.swap_eq (C : Clean G c K) (hd : d ∈ K) (t : V) :
    pair c (insert t (K.erase d)) 0 = insert t ((pair c K 0).erase d) := by
  have h2 := (C.ext hd).1 2
  have h5 := (C.ext hd).1 5
  ext a
  simp only [pair_zero,mem_insert,mem_erase]
  grind

theorem Clean.swap_clean (C : Clean G c K) (hd : d ∈ K) (ht : Outside G c t)
    (nb : ∀ j x, ¬ Exclusive G c K d j x)
    (B : Best G (insert t ((pair c K 0).erase d))) :
    Clean G c (insert t (K.erase d)) := by
  refine ⟨C.toRing7,?_,?_,by rw [C.swap_eq hd]; exact B⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | h
    · exact ht
    · exact C.ext (mem_erase.mp h).2
  · intro j x hx
    obtain ⟨a,ha,ax⟩ := C.support hx
    by_contra! hn
    have hu : ∀ b ∈ K, G.Adj b x → b = d := by
      intro b hb bx
      by_contra ne
      exact hn b (mem_insert_of_mem (mem_erase.mpr ⟨ne,hb⟩)) bx
    exact nb j x ⟨hx,(hu _ ha ax) ▸ ax,fun _ => hu _⟩

end G7
