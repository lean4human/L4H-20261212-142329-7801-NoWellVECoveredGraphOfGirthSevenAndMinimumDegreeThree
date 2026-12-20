import GMultiMin
import GExcludeSwap
import GMerge

namespace G7.Multi
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {D K : Finset V} {h p q d t y : V} {c : Fin 7 → V}

def NoneEx (G : SimpleGraph V) : Prop :=
  ∀ ⦃c K h i p⦄, Clean G c K → h ∈ K → Exclusive G c K h i p → False

def supp (G : SimpleGraph V) (K : Finset V) (y : V) :=
  K.filter fun i => G.Adj i y

def Cond (G : SimpleGraph V) (c : Fin 7 → V) (y h : V) (m : ℕ) (D : Finset V) : Prop :=
  ∃ K, Clean G c K ∧ h ∈ K ∧ (supp G K y).card ≤ m ∧ pair c K 0 = D

theorem outside (H : Hyp G) (hex : NoneEx G) (C : Clean G c K)
    (hh : h ∈ K) (hp : Priv G (pair c K 0) h p) : Outside G c p := by
  rcases (C.priv_pair H hh 0 p).mp hp with hi|⟨_,hi,_⟩
  · exact hi.1
  · exact (hex C hh hi).elim

omit [Fintype V] in
theorem sub_supp (d : V) (nt : ¬G.Adj t y) :
    supp G (insert t (K.erase d)) y ⊆ supp G K y := by
  intro i hi
  obtain ⟨hm,ha⟩ := mem_filter.mp hi
  have h : i ≠ t := fun e => nt (e ▸ ha)
  exact mem_filter.mpr ⟨(mem_erase.mp ((mem_insert.mp hm).resolve_left h)).2,ha⟩

theorem stable_cond (H : Hyp G) (hex : NoneEx G) (ry : Rim G c 0 y) (hy : G.Adj h y)
    (m : ℕ) : Stable G (Cond G c y h m) h := by
  rintro D q d t ⟨K,C,hk,hm,rfl⟩ B hh hq hd dh ht qt B'
  have qo := outside H hex C hk hq
  have dk : d ∈ K := by
    rcases pair_zero.mp hd with rfl|rfl|hm'
    · obtain ⟨i,rfl,_⟩ := C.priv_center ht
      exact (qo.2 i qt.symm).elim
    · obtain ⟨i,rfl,_⟩ := C.priv_center ht
      exact (qo.2 i qt.symm).elim
    · exact hm'
  have C' := C.swap_clean dk (outside H hex C dk ht) (fun _ _ ex => hex C dk ex) B'
  have nt : ¬G.Adj t y := by
    intro e
    exact H.girth.no4 hq.1 qt e hy.symm
      (fun he => privOff B.ind hd ht (he ▸ hh))
      (fun he => qo.2 0 (he.symm ▸ ry.2))
  exact ⟨_,C',mem_insert_of_mem (mem_erase.mpr ⟨dh.symm,hk⟩),
    (card_le_card (sub_supp d nt)).trans hm,C.swap_eq dk t⟩

theorem rim0 (H : Hyp G) (C : Clean G c K) : ∃ y, Rim G c 0 y := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := H.deg (c 0)
  by_contra! hm
  have hh : ∀ v, G.Adj (c 0) v → v = c 1 ∨ v = c 6 := by
    intro v hv
    have hin : ¬ Off c v := fun off => hm v ⟨off,hv⟩
    unfold Off at hin
    push Not at hin
    obtain ⟨i,rfl⟩ := hin
    have he : i = 1 ∨ i = 6 :=
      (show ∀ j : Fin 7, Link 0 j → j = 1 ∨ j = 6 by unfold Link; decide) i
        ((C.edge 0 i).mp hv)
    exact he.imp (congrArg c) (congrArg c)
  have ex := hh x hx
  have ey := hh y hy
  have ez := hh z hz
  grind

theorem active_contact (H : Hyp G) (hex : NoneEx G) (C : Clean G c K)
    (ry : Rim G c 0 y) :
    ∃ h ∈ K, G.Adj h y ∧ ∃ p, Priv G (pair c K 0) h p ∧ Active G (pair c K 0) p := by
  obtain ⟨a,ha,ay⟩ := C.support ry
  have ex : ∃ b ∈ K, G.Adj b y ∧ a ≠ b := by
    by_contra! hn
    exact hex C ha ⟨ry,ay,fun i hi he => (hn i hi he).symm⟩
  obtain ⟨b,hb,by',ne⟩ := ex
  obtain ⟨h,hh,hy,hp⟩ := merge_active H C.best.toMin (C.sub ha) (C.sub hb) ay by' ne
  refine ⟨h,?_,hy,hp⟩
  rcases pair_zero.mp hh with rfl|rfl|hk
  · exact ((by decide : (0 : Fin 7) ≠ 2) (C.rim_unique H ry ⟨ry.1,hy⟩)).elim
  · exact ((by decide : (0 : Fin 7) ≠ 5) (C.rim_unique H ry ⟨ry.1,hy⟩)).elim
  · exact hk

end
end G7.Multi
