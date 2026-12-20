import GForce
import GSwapExtra

namespace G7.Multi
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {D K : Finset V} {h p q d t y : V} {c : Fin 7 → V}

def Stable (G : SimpleGraph V) (P : Finset V → Prop) (h : V) : Prop :=
  ∀ ⦃D q d t⦄, P D → Best G D → h ∈ D → Priv G D h q →
    d ∈ D → d ≠ h → Priv G D d t → G.Adj q t →
    Best G (insert t (D.erase d)) → P (insert t (D.erase d))

theorem minimize (H : Hyp G) (P : Finset V → Prop)
    (hs : Stable G P h) (hd : P D) (B : Best G D) (hh : h ∈ D)
    (hp : Priv G D h p) (ap : Active G D p) :
    ∃ S, P S ∧ Best G S ∧ h ∈ S ∧ ∃ x y, Priv G S h x ∧ Active G S x ∧
      Priv G S h y ∧ x ≠ y ∧ (∀ u, Priv G S h u → Active G S u → u = x) ∧
      ¬ Blocked G S h y := by
  let T := univ.filter fun S => P S ∧ Best G S ∧ h ∈ S ∧ ∃ x, Priv G S h x ∧ Active G S x
  have ne : T.Nonempty := ⟨D,mem_filter.mpr ⟨mem_univ _,hd,B,hh,p,hp,ap⟩⟩
  obtain ⟨S,hm,hmin⟩ := exists_min_image T (fun E => (privs G E h).card) ne
  obtain ⟨ps,b,m,x,hx,ax⟩ := (mem_filter.mp hm).2
  have free : ∀ i j, Priv G S h i → Priv G S h j → Active G S i → i ≠ j →
      ¬ Blocked G S h j := by
    rintro i j hi hj ai ij ⟨r,hr,rh,s,ht,js⟩
    obtain ⟨only,adj⟩ := js
    obtain ⟨b',hits,_⟩ := singleSwap H b hr ht only
    have he := singleEffect H b m hj hr rh ht adj
    let L := insert s (S.erase r)
    have hl : L ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _,hs ps b m hj hr rh ht adj b',b',
        mem_insert_of_mem (mem_erase.mpr ⟨rh.symm,m⟩),i,(he i).mpr ⟨hi,ij⟩,?_⟩
      obtain ⟨z,iz,hz⟩ := ai
      exact ⟨z,iz,fun u => hz ((hits _).mp u)⟩
    have lt : privs G L h ⊂ privs G S h := by
      constructor
      · intro u hu
        exact mem_filter.mpr ⟨mem_univ _,((he u).mp (mem_filter.mp hu).2).1⟩
      · intro sub
        have hj' := sub (show j ∈ privs G S h from mem_filter.mpr ⟨mem_univ _,hj⟩)
        exact ((he j).mp (mem_filter.mp hj').2).2 rfl
    exact (not_lt_of_ge (hmin L hl)) (card_lt_card lt)
  have uniq : ∀ i, Priv G S h i → Active G S i → i = x := by
    intro i hi ai
    by_contra ix
    obtain ⟨u,hu,_,blocked⟩ := twoBlocked H b m hi hx ix ai ax
    by_cases xu : x = u
    · exact free i u hi hu ai (fun he => ix (he.trans xu.symm)) blocked
    exact free x u hx hu ax xu blocked
  have other : ∃ j, Priv G S h j ∧ x ≠ j := by
    by_contra! hf
    exact (singleSwap H b m hx (fun i hi => (hf i hi).symm)).2.2 ax
  obtain ⟨j,hj,xj⟩ := other
  exact ⟨S,ps,b,m,x,j,hx,ax,hj,xj,uniq,free x j hx hj ax xj⟩

end
end G7.Multi
