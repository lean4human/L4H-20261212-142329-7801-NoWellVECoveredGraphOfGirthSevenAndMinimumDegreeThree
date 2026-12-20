import GExcludeRotate

namespace G7
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h d t p x y q : V} {i j : Fin 7}

namespace Exclude
variable (H : Hyp G) (hs : NoSolo G)
include H hs

theorem remaining (C : Clean G c K) (hh : h ∈ K) (hp : Exclusive G c K h 0 p)
    (nb : ∀ x, Priv G (pair c K 0) h x → x ≠ p → ¬ Blocked G (pair c K 0) h x) :
    Blocked G (pair c K 0) h p ∧
    ∃ a q, InnerPriv G c K h a ∧ InnerPriv G c K h q ∧ a ≠ q ∧ Active G (pair c K 0) a ∧
      ∀ x, Priv G (pair c K 0) h x → x ≠ p → x = a ∨ x = q := by
  obtain ⟨a,ha,aa,ap⟩ : ∃ a, Priv G (pair c K 0) h a ∧ Active G (pair c K 0) a ∧ a ≠ p := by
    by_contra! hu
    exact no_one H hs C hh hp hu
  constructor
  · obtain ⟨u,hu,_,bu⟩ := twoBlocked H C.best (C.sub hh) (C.priv_ex H hh hp) ha
      ap.symm (C.active_ex hp) aa
    have up : u = p := Classical.byContradiction fun ne => nb u hu ne bu
    exact up ▸ bu
  obtain ⟨j,eff⟩ := effect H C hh hp
  have hbj : ∀ x, Priv G (pair c K j) h x → ¬ Blocked G (pair c K j) h x := by
    intro x hx hb
    obtain ⟨hx',ne⟩ := (eff x).mp hx
    exact nb x hx' ne (blocked_zero H hs C hb)
  have hj : h ∈ pair c K j := pair_mem.mpr (.inr (.inr hh))
  have aj := (eff a).mpr ⟨ha,ap⟩
  have aaj := active_turn H C hh hp ha ap aa j
  have only : ∀ x, Priv G (pair c K j) h x → Active G (pair c K j) x → x = a := by
    intro x hx ax
    by_contra ne
    obtain ⟨u,hu,_,bu⟩ := twoBlocked H (C.rotate H j) hj hx aj ne ax aaj
    exact hbj u hu bu
  obtain ⟨q,hq,qa⟩ := second_inner H hs C hh hp a
  have qj := (C.priv_pair H hh j q).mpr (.inl hq)
  have all := just_two H hs (C.rotate H j) hj aj qj qa.symm aaj only (hbj q qj)
  obtain ⟨r,hr,rq⟩ := second_inner H hs C hh hp q
  have ra := (all r ((C.priv_pair H hh j r).mpr (.inl hr))).resolve_right rq
  exact ⟨a,q,ra ▸ hr,hq,qa.symm,aa,fun x hx ne => all x ((eff x).mpr ⟨hx,ne⟩)⟩

end Exclude
end G7
