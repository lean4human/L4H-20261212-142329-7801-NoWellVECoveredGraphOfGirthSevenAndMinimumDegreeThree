import GExcludeBlock
import GForce

namespace G7
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h d t p x y q : V} {i j : Fin 7}

namespace Exclude
variable (H : Hyp G) (hs : NoSolo G)
include H hs

theorem reduce_aux (m : ℕ) (C : Clean G c K) (hh : h ∈ K)
    (hp : Exclusive G c K h 0 p) (hm : (privs G (pair c K 0) h).card ≤ m) :
    ∃ L, Clean G c L ∧ h ∈ L ∧ Exclusive G c L h 0 p ∧
      (∀ x, Priv G (pair c L 0) h x → x ≠ p → ¬ Blocked G (pair c L 0) h x) ∧
      (∀ x, Priv G (pair c L 0) h x → Active G (pair c L 0) x →
        Priv G (pair c K 0) h x ∧ Active G (pair c K 0) x) := by
  induction m generalizing K with
  | zero =>
    have hpos : 0 < (privs G (pair c K 0) h).card :=
      card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,C.priv_ex H hh hp⟩⟩
    omega
  | succ m ih =>
    by_cases hb : ∀ x, Priv G (pair c K 0) h x → x ≠ p → ¬ Blocked G (pair c K 0) h x
    · exact ⟨K,C,hh,hp,hb,fun _ hx ax => ⟨hx,ax⟩⟩
    push Not at hb
    obtain ⟨x,hx,xp,d,hd,dh,t,ht,hu,xt⟩ := hb
    obtain ⟨s,C',he⟩ := swap_one H hs C hd ht hu
    let L := insert t (K.erase d)
    have hh' : h ∈ L := mem_insert_of_mem (mem_erase.mpr ⟨dh.symm,hh⟩)
    have heff (y : V) : Priv G (pair c L 0) h y ↔ Priv G (pair c K 0) h y ∧ y ≠ x := by
      rw [show pair c L 0 = _ from he]
      exact singleEffect H C.best (C.sub hh) hx hd dh ht xt y
    have hp' : Exclusive G c L h 0 p := by
      have hp1 := (heff p).mpr ⟨C.priv_ex H hh hp,xp.symm⟩
      exact ⟨hp.1,hp1.1,fun _ ha => hp1.2 (C'.sub ha)⟩
    have hl : (privs G (pair c L 0) h).card < (privs G (pair c K 0) h).card := by
      apply card_lt_card
      constructor
      · intro y hy
        exact mem_filter.mpr ⟨mem_univ _,((heff _).mp (mem_filter.mp hy).2).1⟩
      · intro hsub
        exact ((heff x).mp (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ _,hx⟩))).2).2 rfl
    obtain ⟨T,ct,hm',pt,nb,ht'⟩ := ih C' hh' hp' (show (privs G (pair c L 0) h).card ≤ m by omega)
    refine ⟨T,ct,hm',pt,nb,?_⟩
    intro y hy ay
    obtain ⟨hyl,z,yz,hz⟩ := ht' y hy ay
    rw [he] at hz
    exact ⟨((heff y).mp hyl).1,z,yz,fun he' => hz (((singleSwap H C.best hd ht hu).2.1 _).mpr he')⟩

theorem no_one (C : Clean G c K) (hh : h ∈ K) (hp : Exclusive G c K h 0 p)
    (ha : ∀ x, Priv G (pair c K 0) h x → Active G (pair c K 0) x → x = p) : False := by
  obtain ⟨L,cl,hl,pl,nb,prev⟩ := reduce_aux H hs _ C hh hp le_rfl
  exact cl.observe H hl (cl.priv_ex H hl pl) pl.1.2.symm
    (fun x hx ax => ha x (prev x hx ax).1 (prev x hx ax).2) nb

theorem just_two {D : Finset V} (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (ap : Active G D p)
    (ha : ∀ x, Priv G D h x → Active G D x → x = p) (nb : ¬ Blocked G D h q) :
    ∀ x, Priv G D h x → x = p ∨ x = q := by
  by_contra more
  obtain ⟨z,pz,hz⟩ := ap
  obtain ⟨c,K,C,_,he,hh',hp'⟩ := forceCleanMore H B hh hp hq ne pz hz ha nb more
  exact no_one H hs C hh' hp' (by rw [he]; exact ha)

end Exclude
end G7
