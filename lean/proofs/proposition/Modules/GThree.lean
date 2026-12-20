import GClean
import GSwapExtra

namespace G7
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h d p q t u x : V}

theorem Clean.sub (_C : Clean G c K) : K ⊆ pair c K 0 := by
  intro x hx
  exact pair_zero.mpr (.inr (.inr hx))

theorem Clean.ind (C : Clean G c K) : Ind G K :=
  fun _ _ hx hy => C.best.ind (C.sub hx) (C.sub hy)

theorem Clean.pairCard (C : Clean G c K) : (pair c K 0).card = K.card+2 := by
  have hn : c 2 ∉ insert (c 5) K := by
    simp [C.disjoint 2, C.inj.ne (show (2 : Fin 7) ≠ 5 by decide)]
  change (insert (c 2) (insert (c 5) K)).card = _
  rw [card_insert_of_notMem hn,card_insert_of_notMem (C.disjoint 5)]

theorem Clean.avoidOld (C : Clean G c K) (H : Hyp G)
    (hh : h ∈ K) (hp : Priv G (pair c K 0) h p) (hp0 : G.Adj p (c 0))
    (hx : G.Adj h x) {i : Fin 7} (hi : i = 2 ∨ i = 5) : ¬ G.Adj (c i) x := by
  intro he
  have hi' : c i ∈ pair c K 0 := pair_zero.mpr (by rcases hi with rfl | rfl <;> simp)
  have xp : x ≠ p := by
    rintro rfl
    exact (C.ext hh).1 i (hp.2 hi' he).symm
  let j : Fin 7 := if i=2 then 1 else 6
  have hj : Link 0 j ∧ Link j i ∧ j ≠ 0 ∧ i ≠ 0 := by
    rcases hi with rfl | rfl <;> simp [j, Link]
  have pn : p ≠ c j := fun e => (C.ext hh).2 j (e ▸ hp.1).symm
  have xn : x ≠ c j := fun e => (C.ext hh).2 j (e ▸ hx).symm
  exact H.girth.no6 hp.1 hp0 ((C.edge 0 j).mpr hj.1)
    ((C.edge j i).mpr hj.2.1) he hx.symm ((C.ext hh).1 0) pn
    (C.inj.ne hj.2.2.2.symm) xn.symm ((C.ext hh).1 i).symm xp

theorem Clean.noShared (C : Clean G c K) (H : Hyp G)
    (hh : h ∈ K) (hd : d ∈ K) (ne : d ≠ h)
    (hp : Priv G (pair c K 0) h p) (hp0 : G.Adj p (c 0))
    (ht : Priv G (pair c K 0) d t) (ht0 : G.Adj (c 0) t)
    (hx : G.Adj h x) : ¬ G.Adj d x := by
  intro dx
  have pt : p ≠ t := fun e => ne (hp.2 (C.sub hd) (e.symm ▸ ht.1))
  have tx : t ≠ x := fun e => ne (ht.2 (C.sub hh) (e.symm ▸ hx)).symm
  have xp : x ≠ p := fun e => ne (hp.2 (C.sub hd) (e ▸ dx))
  exact H.girth.no6 hp.1 hp0 ht0 ht.1.symm dx hx.symm
    ((C.ext hh).1 0) pt ((C.ext hd).1 0).symm tx ne xp

def triple (K : Finset V) (h d q a b : V) :=
  insert q (insert a (insert b ((K.erase h).erase d)))

theorem Clean.triple_lt (C : Clean G c K) (hh : h ∈ K) (hd : d ∈ K)
    (ne : d ≠ h) (q a b : V) : (triple K h d q a b).card < (pair c K 0).card := by
  let F := (K.erase h).erase d
  have h₁ := card_erase_add_one hh
  have h₂ := card_erase_add_one (mem_erase.mpr ⟨ne,hd⟩)
  have h₃ := card_insert_le b F
  have h₄ := card_insert_le a (insert b F)
  have h₅ := card_insert_le q (insert a (insert b F))
  rw [C.pairCard,triple]
  unfold F at *
  omega

end
end G7
