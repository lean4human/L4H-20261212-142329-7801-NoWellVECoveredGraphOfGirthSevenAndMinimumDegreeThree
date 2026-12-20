import GOne
import GContactShift

namespace G7
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h t p q x : V} {i j l : Fin 7}

omit [Fintype V] in
theorem Sole.shift (s : Sole G c K h t) (v : Fin 7) (rev : Bool) :
    Sole G (fun i => c (turn v rev i)) K h t :=
  ⟨s.mem,(inner_shift v rev).mpr s.inner,fun _ hx => s.unique _ ((inner_shift v rev).mp hx)⟩

theorem Sole.another (s : Sole G c K h t) (H : Hyp G) (C : Clean G c K)
    (hp : Exclusive G c K h i p) :
    ∃ j x, Exclusive G c K h j x ∧ Far i j := by
  have h0 : Exclusive G (fun k => c (turn i false k)) K h 0 p := by
    rw [exclusive_shift,turn_zero]
    exact hp
  obtain ⟨v,x,hx,hv⟩ := (s.shift i false).other H (C.shift H i false) h0
  refine ⟨turn i false v,x,(exclusive_shift i false).mp hx,?_⟩
  exact (show ∀ a b : Fin 7, Far 0 b → Far a (turn a false b) by
    unfold Far turn
    decide) i v hv

theorem Clean.two_contacts (C : Clean G c K) (H : Hyp G) (hh : h ∈ K)
    (hp : Exclusive G c K h i p) (hq : Exclusive G c K h j q)
    (ij : i ≠ j) (hx : Rim G c l x) (ax : G.Adj h x) : x=p ∨ x=q := by
  obtain ⟨v,hv⟩ := C.select_contacts H hh
  have hi := hv i p hp.1 hp.2.1
  have hj := hv j q hq.1 hq.2.1
  have he := hv l x hx ax
  have hl : l=i ∨ l=j := by grind
  rcases hl with rfl | rfl
  · exact .inl (C.contact_unique H (C.ext hh) hx hp.1 ax hp.2.1)
  exact .inr (C.contact_unique H (C.ext hh) hx hq.1 ax hq.2.1)

theorem Sole.priv_cases (s : Sole G c K h t) (H : Hyp G) (C : Clean G c K)
    (hp : Exclusive G c K h i p) (hq : Exclusive G c K h j q)
    (ij : i ≠ j) (hx : Priv G K h x) : x=t ∨ x=p ∨ x=q := by
  by_cases he : ∃ l, G.Adj (c l) x
  · obtain ⟨l,hl⟩ := he
    have ho : Off c x := fun k hk => (C.ext s.mem).2 k (hk ▸ hx.1.symm)
    exact .inr (C.two_contacts H s.mem hp hq ij (show Rim G c l x from ⟨ho,hl⟩) hx.1)
  exact .inl (s.unique x ⟨⟨fun k hk => (C.ext s.mem).2 k (hk ▸ hx.1.symm),
    fun k hk => he ⟨k,hk⟩⟩,hx⟩)

theorem Clean.boundary_hit (C : Clean G c K) (hx : ¬ Hit G K x) (ho : Off c x) :
    Outside G c x := by
  refine ⟨ho,fun i ha => ?_⟩
  obtain ⟨k,mk,ka⟩ := C.support (i := i) ⟨ho,ha⟩
  exact hx (.inr ⟨k,mk,ka.symm⟩)

theorem Clean.ext_unhit (C : Clean G c K) (hx : ¬ Hit G K x)
    (ho : Off c x) : ¬ Hit G (pair c K i) x := fun hm => hx ((C.off_hit i ho).mp hm)

end G7
