import GExcludePair

namespace G7
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h d t p x y q : V} {i j : Fin 7}

namespace Exclude
variable (H : Hyp G) (hs : NoSolo G)
include H hs

private theorem finish {a : V} (C : Clean G c K) (hh : h ∈ K)
    (hp : Exclusive G c K h 0 p) (ha : G.Adj h a)
    (hd : d ∈ pair c K 0) (ht : Priv G (pair c K 0) d t)
    (hu : ∀ x, Priv G (pair c K 0) d x → x = t) (pt : G.Adj p t)
    (C' : Clean G c (insert t (K.erase d)))
    (C'' : Clean G c (insert a ((insert t (K.erase d)).erase h))) : False := by
  have th : t ≠ h := fun e => privOff C.best.ind hd ht (e.symm ▸ C.sub hh)
  have tm : t ∈ insert a ((insert t (K.erase d)).erase h) :=
    mem_insert_of_mem (mem_erase.mpr ⟨th,mem_insert_self ..⟩)
  have ep : Exclusive G c (insert a ((insert t (K.erase d)).erase h)) t 0 p := by
    refine ⟨hp.1,pt.symm,?_⟩
    intro u um up
    rcases mem_insert.mp um with rfl | um
    · exact (H.girth.no3 ha up hp.2.1.symm).elim
    obtain ⟨ne,um⟩ := mem_erase.mp um
    rcases mem_insert.mp um with he | um
    · exact he
    · exact (ne (hp.2.2 (mem_erase.mp um).2 up)).elim
  obtain ⟨x,hx,xd⟩ := second_inner H hs C'' tm ep d
  apply xd
  apply (singleReverse H C.best hd ht hu).2
  rw [← C.swap_eq (sole_of_full H C hd hu).mem t]
  apply (C'.priv_pair H (mem_insert_self ..) 0 x).mpr
  refine .inl ⟨hx.1,hx.2.1,?_⟩
  intro y ym yx
  by_cases yh : y = h
  · subst y
    have xp : x ≠ p := fun e => hx.1.2 0 (e.symm ▸ hp.1.2)
    exact (H.girth.no4 hx.2.1 yx.symm hp.2.1 pt th xp).elim
  exact hx.2.2 (mem_insert_of_mem (mem_erase.mpr ⟨yh,ym⟩)) yx

theorem zero (C : Clean G c K) (hh : h ∈ K) (hp : Exclusive G c K h 0 p) :
    False := by
  obtain ⟨L,cl,hl,pl,nb,_⟩ := reduce_aux H hs _ C hh hp le_rfl
  obtain ⟨⟨d,hd,dh,t,ht,hu,pt⟩,a,q,ha,hq,aq,aa,all⟩ := remaining H hs cl hl pl nb
  obtain ⟨_,ct,he⟩ := swap_one H hs cl hd ht hu
  let T := insert t (L.erase d)
  have hm : h ∈ T := mem_insert_of_mem (mem_erase.mpr ⟨dh.symm,hl⟩)
  have eff (x : V) : Priv G (pair c T 0) h x ↔ Priv G (pair c L 0) h x ∧ x ≠ p := by
    rw [show pair c T 0 = _ from he]
    exact singleEffect H cl.best (cl.sub hl) (cl.priv_ex H hl pl) hd dh ht pt x
  have keep (x : V) (hx : InnerPriv G c L h x) : Priv G (pair c T 0) h x :=
    (eff x).mpr ⟨(cl.priv_pair H hl 0 x).mpr (.inl hx),
      fun e => hx.1.2 0 (e.symm ▸ pl.1.2)⟩
  have all' (x : V) (hx : Priv G (pair c T 0) h x) : x = a ∨ x = q :=
    all x ((eff x).mp hx).1 ((eff x).mp hx).2
  obtain ⟨z,az,hz⟩ := aa
  have hz' : ¬ Hit G (pair c T 0) z := by
    rw [show pair c T 0 = _ from he]
    exact fun e => hz (((singleSwap H cl.best hd ht hu).2.1 z).mp e)
  have B := (activeSwap H ct.best (ct.sub hm) (keep a ha) (keep q hq) aq all' az hz').1
  have noex : ∀ i x, ¬ Exclusive G c T h i x := by
    intro i x ex
    have avoid : ¬ (i = 2 ∨ i = 5) := fun hi =>
      cl.avoidOld H hl (cl.priv_ex H hl pl) pl.1.2.symm ex.2.1 hi ex.1.2
    have px := (ct.priv_pair H hm 0 x).mpr
      (.inr ⟨i,ex,fun e => avoid (.inl e),fun e => avoid (.inr e)⟩)
    rcases all' x px with rfl | rfl
    · exact ha.1.2 i ex.1.2
    · exact hq.1.2 i ex.1.2
  exact finish H hs cl hl pl ha.2.1 hd ht hu pt ct (ct.swap_clean hm ha.1 noex B)

end Exclude

theorem no_exclusive (H : Hyp G) (hsole : NoSolo G) (C : Clean G c K)
    (hh : h ∈ K) (hp : Exclusive G c K h i p) : False := by
  apply Exclude.zero H hsole (C.shift H i false) hh (p := p)
  rw [exclusive_shift,turn_zero]
  exact hp

end G7
