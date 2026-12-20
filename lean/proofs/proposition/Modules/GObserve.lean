import GTriple
import GRingGeom

namespace G7
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h d p q t u x : V} {i : Fin 7}

theorem Clean.priv_center (C : Clean G c K) (hx : Priv G (pair c K 0) (c i) x) :
    ∃ j, x=c j ∧ Link i j := by
  by_cases ho : Off c x
  · obtain ⟨k,km,ka⟩ := C.support (i := i) ⟨ho,hx.1⟩
    exact ((C.ext km).1 i (hx.2 (C.sub km) ka)).elim
  unfold Off at ho
  push Not at ho
  obtain ⟨j,rfl⟩ := ho
  exact ⟨j,rfl,(C.edge _ _).mp hx.1⟩

private theorem ring_leg : ∀ i j k : Fin 7, i=2 ∨ i=5 → Link i j →
    Link i k → Link 0 k → j ≠ k → j=3 ∨ j=4 := by
  unfold Link
  decide

theorem Clean.opposite_contact (C : Clean G c K) (H : Hyp G)
    (hh : h ∈ K) (hp : Priv G (pair c K 0) h p) (hp0 : G.Adj p (c 0))
    (hq : Priv G (pair c K 0) h q) (ne : p ≠ q)
    (ha : ∀ x, Priv G (pair c K 0) h x → Active G (pair c K 0) x → x = p)
    (nb : ¬ Blocked G (pair c K 0) h q) :
    ∃ j, (j=3 ∨ j=4) ∧ Rim G c j q := by
  have nz : ¬ Hit G (pair c K 0) (c 0) := fun m => (C.hit_ring 0 0).mp m rfl
  obtain ⟨d,dm,dh,u,t,du,dt,ut,only,qu,zt,_⟩ :=
    twoPoint H C.best (C.sub hh) hp hq ne hp0 nz ha nb
  have old : ∃ i, (i=2 ∨ i=5) ∧ d=c i := by
    rcases pair_zero.mp dm with e | e | hd
    · exact ⟨2,.inl rfl,e⟩
    · exact ⟨5,.inr rfl,e⟩
    have O : Obstruction G c K h d p q t u :=
      ⟨C,hh,hd,dh,hp,hp0,hq,ha,ne,dt,zt,only,qu⟩
    exact (O.impossible H).elim
  obtain ⟨i,hi,rfl⟩ := old
  obtain ⟨j,rfl,hj⟩ := C.priv_center du
  obtain ⟨k,rfl,hk⟩ := C.priv_center dt
  exact ⟨j, ring_leg i j k hi hj hk ((C.edge _ _).mp zt) (fun he => ut (congrArg c he)),
    fun l he => (C.ext hh).2 l (he ▸ hq.1.symm),qu.symm⟩

theorem Clean.opposite_unique (C : Clean G c K) (H : Hyp G)
    (hh : h ∈ K) {j : Fin 7} (hi : i=3 ∨ i=4) (hj : j=3 ∨ j=4)
    (hi' : Rim G c i x) (hj' : Rim G c j q) (hx : G.Adj h x) (hq : G.Adj h q) :
    x=q := by
  have eq : i=j := by
    rcases C.contact_far H (C.ext hh) hi' hj' hx hq with e | hf
    · exact e
    exact (show ∀ i j : Fin 7, i=3 ∨ i=4 → j=3 ∨ j=4 → Far i j → i=j by
      unfold Far
      decide) i j hi hj hf
  subst j
  exact C.contact_unique H (C.ext hh) hi' hj' hx hq

end G7
