import GSwap

namespace G7
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Finset V} {h p q z : V}

theorem singleReverse (H : Hyp G) (B : Best G D) (hh : h ∈ D)
    (hp : Priv G D h p) (he : ∀ u, Priv G D h u → u = p) :
    Priv G (insert p (D.erase h)) p h ∧
      ∀ x, Priv G (insert p (D.erase h)) p x → x = h := by
  have off := privOff B.ind hh hp
  refine ⟨⟨hp.1.symm, ?_⟩, ?_⟩
  · intro x xm xh
    rcases mem_insert.mp xm with e | m
    · exact e
    exact (B.ind (mem_erase.mp m).2 hh xh).elim
  intro x hx
  have dx := (singleSwap H B hh hp he).2.1 x |>.mp
    (.inr ⟨p, mem_insert_self .., hx.1.symm⟩)
  rcases dx with xm | ⟨d, dm, xd⟩
  · exact hp.2 xm hx.1.symm
  have dh : d = h := by
    by_contra ne
    have dp := hx.2 (mem_insert_of_mem (mem_erase.mpr ⟨ne, dm⟩)) xd.symm
    exact off (dp ▸ dm)
  subst d
  exact (H.girth.no3 hp.1 hx.1 xd).elim

theorem activeSwap (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (he : ∀ x, Priv G D h x → x = p ∨ x = q)
    (pz : G.Adj p z) (hz : ¬ Hit G D z) :
    Best G (insert p (D.erase h)) ∧
      ∀ x, Hit G (insert p (D.erase h)) x ↔ x = z ∨ (Hit G D x ∧ x ≠ q) := by
  let S := insert p (D.erase h)
  have pm : p ∈ S := mem_insert_self ..
  have cov : Hit G S h := .inr ⟨p, pm, hp.1⟩
  have sub : D.erase h ⊆ S := subset_insert ..
  have ind : Ind G S := by
    rw [show S = D.erase h ∪ {p} by simp [S]]
    refine exInd B.ind ?_ ?_
    · intro a b am bm ab
      exact ab.ne ((mem_singleton.mp am).trans (mem_singleton.mp bm).symm)
    · intro a am b bm ba
      rw [mem_singleton.mp am] at ba
      exact hp.2 bm ba
  have ve : VE G S := by
    apply exVE H B sub cov
    intro x hx ax
    rcases he x hx with rfl | rfl
    · exact .inl pm
    exact ((twoInactive H B hh hp hq ne he ⟨z, pz, hz⟩).1 ax).elim
  have sz : S.card = D.card := by
    have off : p ∉ D.erase h := fun m => privOff B.ind hh hp (mem_erase.mp m).2
    have pos : 0 < D.card := card_pos.mpr ⟨h, hh⟩
    rw [show S = insert p (D.erase h) by rfl, card_insert_of_notMem off, card_erase_of_mem hh]
    omega
  have m := H.tight B.toMin ⟨ind, ve⟩ sz
  have nq : ¬ Hit G S q := by
    rintro (qm | ⟨d, dm, qd⟩)
    · rcases mem_insert.mp qm with qp | a
      · exact ne qp.symm
      exact privOff B.ind hh hq (mem_erase.mp a).2
    rcases mem_insert.mp dm with rfl | a
    · exact H.girth.no3 hq.1 qd hp.1.symm
    exact (mem_erase.mp a).1 (hq.2 (mem_erase.mp a).2 qd.symm)
  have hits : ∀ x, Hit G S x ↔ x = z ∨ (Hit G D x ∧ x ≠ q) := by
    intro x
    constructor
    · intro xs
      by_cases dx : Hit G D x
      · exact .inr ⟨dx, fun e => nq (e ▸ xs)⟩
      left
      rcases xs with xm | ⟨d, dm, xd⟩
      · rcases mem_insert.mp xm with rfl | a
        · exact (dx (.inr ⟨h, hh, hp.1.symm⟩)).elim
        exact (dx (.inl (mem_erase.mp a).2)).elim
      rcases mem_insert.mp dm with rfl | a
      · exact twoUnique H B hh hp hq ne he pz hz x xd.symm dx
      exact (dx (.inr ⟨d, (mem_erase.mp a).2, xd⟩)).elim
    · rintro (rfl | ⟨dx, xq⟩)
      · exact .inr ⟨p, pm, pz.symm⟩
      by_contra nx
      exact nx (.inl ((he x (lostPriv sub cov dx nx)).resolve_right xq ▸ pm))
  refine ⟨⟨m, ?_⟩, hits⟩
  intro R mr
  have eq : covered G S = insert z ((covered G D).erase q) := by
    ext x
    simp [covered, hits x, and_comm]
  have qm : q ∈ covered G D := mem_filter.mpr ⟨mem_univ _, .inr ⟨h, hh, hq.1.symm⟩⟩
  have nz : z ∉ (covered G D).erase q :=
    fun zm => hz (mem_filter.mp (mem_erase.mp zm).2).2
  have pos : 0 < (covered G D).card := card_pos.mpr ⟨q, qm⟩
  change (covered G R).card ≤ (covered G S).card
  rw [eq, card_insert_of_notMem nz, card_erase_of_mem qm]
  have le := B.max mr
  omega

end
end G7
