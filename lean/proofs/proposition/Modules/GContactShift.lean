import GContact

namespace G7

def turn (v : Fin 7) (rev : Bool) (i : Fin 7) := if rev then v-i else v+i

theorem turn_zero (v : Fin 7) (rev : Bool) : turn v rev 0 = v := by
  cases rev <;> simp [turn]

theorem turn_inj (v : Fin 7) (rev : Bool) : Function.Injective (turn v rev) := by
  intro i j h
  cases rev <;> simpa [turn] using h

theorem turn_surj (v : Fin 7) (rev : Bool) : Function.Surjective (turn v rev) :=
  Finite.surjective_of_injective (turn_inj v rev)

theorem turn_link (v : Fin 7) (rev : Bool) (i j : Fin 7) :
    Link (turn v rev i) (turn v rev j) ↔ Link i j := by
  cases rev
  · simp [turn,Link,add_assoc]
  · have h : ∀ x y z : Fin 7, x-y+1 = x-z ↔ z+1 = y := by decide
    simp [turn,Link,h,or_comm]

variable {V : Type} {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h x : V} (v : Fin 7) (rev : Bool)

theorem off_shift : Off (fun i => c (turn v rev i)) x ↔ Off c x := by
  constructor
  · intro ho i
    obtain ⟨j,rfl⟩ := turn_surj v rev i
    exact ho j
  · exact fun ho i => ho _

theorem outside_shift :
    Outside G (fun i => c (turn v rev i)) x ↔ Outside G c x := by
  rw [Outside,Outside,off_shift]
  constructor
  · rintro ⟨ho,hx⟩
    refine ⟨ho,?_⟩
    intro i
    obtain ⟨j,rfl⟩ := turn_surj v rev i
    exact hx j
  · exact fun h => ⟨h.1,fun i => h.2 _⟩

theorem rim_shift {i : Fin 7} :
    Rim G (fun j => c (turn v rev j)) i x ↔ Rim G c (turn v rev i) x := by
  rw [Rim,Rim,off_shift]

theorem exclusive_shift {i : Fin 7} :
    Exclusive G (fun j => c (turn v rev j)) K h i x ↔ Exclusive G c K h (turn v rev i) x := by
  rw [Exclusive,Exclusive,rim_shift]

theorem inner_shift :
    InnerPriv G (fun i => c (turn v rev i)) K h x ↔ InnerPriv G c K h x := by
  rw [InnerPriv,InnerPriv,outside_shift]

theorem pair_shift (i : Fin 7) :
    pair (fun j => c (turn v rev j)) K i = pair c K (turn v rev i) := by
  classical
  have he : ∀ e k : Fin 7, e-(k+2) = e-k+5 ∧ e-(k+5) = e-k+2 := by decide
  cases rev
  · simp [pair,turn,add_assoc]
  · simp only [pair,turn,↓reduceIte,(he v i).1,(he v i).2]
    exact Finset.insert_comm _ _ _

variable [Fintype V]

theorem Clean.shift (C : Clean G c K) (H : Hyp G) (v : Fin 7) (rev : Bool) :
    Clean G (fun i => c (turn v rev i)) K := by
  refine ⟨⟨C.inj.comp (turn_inj v rev),?_⟩,?_,?_,?_⟩
  · intro i j
    exact (C.edge _ _).trans (turn_link v rev i j)
  · intro h hh
    exact (outside_shift v rev).mpr (C.ext hh)
  · intro i x hx
    exact C.support ((rim_shift v rev).mp hx)
  · rw [pair_shift,turn_zero]
    exact C.rotate H v

end G7
