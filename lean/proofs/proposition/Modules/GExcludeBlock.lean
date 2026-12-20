import GExcludeSwap

namespace G7
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h d t p x y q : V} {i j : Fin 7}

abbrev NoSolo (G : SimpleGraph V) : Prop := ∀ {c K h t i x}, Clean G c K → Sole G c K h t →
  Exclusive G c K h i x → False

namespace Exclude

private theorem arc_pair : ∀ i : Fin 7, ∀ j : Fin 7, j = i+2 ∨ j = i+5 →
    ∃ a b, a ≠ b ∧ Link j a ∧ Link j b ∧
      (∀ k, k = i+2 ∨ k = i+5 → Link k a → k = j) ∧
      (∀ k, k = i+2 ∨ k = i+5 → Link k b → k = j) := by
  intro i j hj
  rcases hj with rfl | rfl
  · refine ⟨i+1,i+3,?_⟩
    revert i
    unfold Link
    decide
  · refine ⟨i+4,i+6,?_⟩
    revert i
    unfold Link
    decide

private theorem nonsolo (C : Clean G c K) (hj : j = i+2 ∨ j = i+5)
    (hu : ∀ x, Priv G (pair c K i) (c j) x → x = t) : False := by
  obtain ⟨a,b,hne,ea,eb,fa,fb⟩ := arc_pair i j hj
  have hp : ∀ l, Link j l → (∀ k, k = i+2 ∨ k = i+5 → Link k l → k = j) → c l = t := by
    intro l ha h
    apply hu
    refine ⟨(C.edge _ _).mpr ha,?_⟩
    intro d hd he
    rcases pair_mem.mp hd with rfl | rfl | hd
    · exact congrArg c (h _ (.inl rfl) ((C.edge _ _).mp he))
    · exact congrArg c (h _ (.inr rfl) ((C.edge _ _).mp he))
    · exact ((C.ext hd).2 l he.symm).elim
  exact hne (C.inj ((hp a ea fa).trans (hp b eb fb).symm))

theorem sole_of_full (H : Hyp G) (C : Clean G c K) (hd : d ∈ pair c K i)
    (hu : ∀ x, Priv G (pair c K i) d x → x = t) : Sole G c K d t := by
  have dm : d ∈ K := by
    rcases pair_mem.mp hd with rfl | rfl | hd
    · exact (nonsolo C (.inl rfl) hu).elim
    · exact (nonsolo C (.inr rfl) hu).elim
    · exact hd
  have all : ∀ x, InnerPriv G c K d x → x = t :=
    fun x hx => hu _ ((C.priv_pair H dm i x).mpr (.inl hx))
  obtain ⟨a,ha⟩ := C.inner_exists H dm
  exact ⟨dm,all a ha ▸ ha,all⟩

variable (H : Hyp G) (hs : NoSolo G)
include H hs

theorem blocked_zero (C : Clean G c K) (hb : Blocked G (pair c K i) h p) :
    Blocked G (pair c K 0) h p := by
  obtain ⟨d,hd,ne,t,_,hu,pt⟩ := hb
  have s := sole_of_full H C hd hu
  refine ⟨d,C.sub s.mem,ne,t,(C.priv_pair H s.mem 0 t).mpr (.inl s.inner),?_,pt⟩
  intro x hx
  rcases (C.priv_pair H s.mem 0 x).mp hx with hi | ⟨j,hj,_⟩
  · exact s.unique x hi
  · exact (hs C s hj).elim

theorem swap_one (C : Clean G c K) (hd : d ∈ pair c K 0)
    (ht : Priv G (pair c K 0) d t) (hu : ∀ x, Priv G (pair c K 0) d x → x = t) :
    Sole G c K d t ∧ Clean G c (insert t (K.erase d)) ∧
      pair c (insert t (K.erase d)) 0 = insert t ((pair c K 0).erase d) := by
  have s := sole_of_full H C hd hu
  exact ⟨s,C.swap_clean s.mem s.inner.1 (fun _ _ => hs C s)
    (singleSwap H C.best hd ht hu).1,C.swap_eq s.mem t⟩

end Exclude
end G7
