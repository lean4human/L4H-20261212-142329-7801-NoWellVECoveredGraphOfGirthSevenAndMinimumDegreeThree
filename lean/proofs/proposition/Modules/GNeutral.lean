import GNeutralBase
import GExcludeSwap

namespace G7
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h t d u p q x : V} {i j : Fin 7}

theorem Sole.noPure (s : Sole G c K h t) (H : Hyp G) (C : Clean G c K)
    (hp : Exclusive G c K h i p) (hq : Exclusive G c K h j q) (ij : i ≠ j)
    (sd : Sole G c K d u) (ne : d ≠ h) (pu : G.Adj p u)
    (nb : ∀ k a, ¬ Exclusive G c K d k a) : False := by
  have only : ∀ x, Priv G (pair c K 0) d x → x = u := by
    intro y hy
    rcases (C.priv_pair H sd.mem 0 y).mp hy with h | ⟨k,hk,_⟩
    · exact sd.unique _ h
    exact (nb k y hk).elim
  have B := (singleSwap H C.best (C.sub sd.mem)
    ((C.priv_pair H sd.mem 0 u).mpr (.inl sd.inner)) only).1
  exact s.noPureAux H C hp hq ij sd.mem ne sd.inner.2 pu
    (C.swap_clean sd.mem sd.inner.1 nb B)

theorem Sole.label_far (s : Sole G c K h t) (H : Hyp G) (C : Clean G c K)
    (hp : Exclusive G c K h i p) (hj : ∀ l y, Exclusive G c K h l y → l=i ∨ l=j) :
    Far i j := by
  obtain ⟨l,x,hx,hf⟩ := s.another H C hp
  rcases hj l x hx with e | e
  · subst l
    exact ((show ∀ i : Fin 7, ¬ Far i i by unfold Far; decide) i hf).elim
  exact e ▸ hf

theorem Clean.rim_collision (C : Clean G c K) (H : Hyp G)
    (hh : h ∈ K) (hd : d ∈ K)
    (hp : Priv G K h p) (hq : Priv G K h q)
    (hx : Priv G K d x) (hu : Priv G K d u)
    (ax : G.Adj p x) (au : G.Adj q u) : x=u := by
  by_contra xn
  have dx : d ≠ p := fun e => privOff C.ind hh hp (e ▸ hd)
  have du : d ≠ q := fun e => privOff C.ind hh hq (e ▸ hd)
  have xh : x ≠ h := fun e => privOff C.ind hd hx (e.symm ▸ hh)
  have uh : u ≠ h := fun e => privOff C.ind hd hu (e.symm ▸ hh)
  by_cases pq : p=q
  · subst q
    exact H.girth.no4 hx.1 ax.symm au hu.1.symm dx xn
  exact H.girth.no6 hx.1 ax.symm hp.1.symm hq.1 au hu.1.symm dx xh pq uh.symm du.symm (Ne.symm xn)

end G7
