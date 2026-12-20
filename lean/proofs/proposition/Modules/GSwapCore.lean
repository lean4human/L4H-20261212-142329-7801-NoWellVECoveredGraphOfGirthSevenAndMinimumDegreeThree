import GBase

namespace G7
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D S R : Finset V} {h p q z d t : V}

theorem privOff (I : Ind G D) (hh : h ∈ D) (hp : Priv G D h p) : p ∉ D :=
  fun hD => I hh hD hp.1

theorem lostPriv (sub : D.erase h ⊆ S) (cov : Hit G S h)
    (hx : Hit G D p) (hy : ¬ Hit G S p) : Priv G D h p := by
  have only : ∀ ⦃x⦄, x ∈ D → G.Adj x p → x = h := by
    intro x xD xp
    by_contra ne
    exact hy (.inr ⟨x, sub (mem_erase.mpr ⟨ne, xD⟩), xp.symm⟩)
  refine ⟨?_, only⟩
  rcases hx with pm | ⟨x, xD, px⟩
  · by_cases e : p = h
    · exact (hy (e ▸ cov)).elim
    exact (hy (.inl (sub (mem_erase.mpr ⟨e, pm⟩)))).elim
  · exact only xD px.symm ▸ px.symm

theorem privKeep (hx : Priv G D d p) (avoid : ∀ x ∈ R, ¬ G.Adj x p) :
    Priv G (D.erase h ∪ R) d p := by
  refine ⟨hx.1, ?_⟩
  intro x xm xp
  rcases mem_union.mp xm with e | a
  · exact hx.2 (mem_erase.mp e).2 xp
  exact (avoid x a xp).elim

theorem exInd (I : Ind G D) (Rind : Ind G R)
    (sep : ∀ x ∈ R, ∀ y ∈ D, G.Adj y x → y = h) : Ind G (D.erase h ∪ R) := by
  intro x y xm ym xy
  rcases mem_union.mp xm with a | a <;> rcases mem_union.mp ym with b | b
  · exact I (mem_erase.mp a).2 (mem_erase.mp b).2 xy
  · exact (mem_erase.mp a).1 (sep y b x (mem_erase.mp a).2 xy)
  · exact (mem_erase.mp b).1 (sep x a y (mem_erase.mp b).2 xy.symm)
  · exact Rind a b xy

theorem exLarge (hh : h ∈ D)
    (off : ∀ x ∈ R, x ∉ D) (pm : p ∈ R) (qm : q ∈ R) (ne : p ≠ q) :
    D.card < (D.erase h ∪ R).card := by
  have dis : Disjoint (D.erase h) R :=
    disjoint_left.mpr fun _ xm xr => off _ xr (mem_erase.mp xm).2
  have sz : 1 < R.card := one_lt_card.mpr ⟨p, pm, q, qm, ne⟩
  have pos : 0 < D.card := card_pos.mpr ⟨h, hh⟩
  rw [card_union_of_disjoint dis, card_erase_of_mem hh]
  omega

variable [Fintype V]

theorem singleSwap (H : Hyp G) (B : Best G D) (hh : h ∈ D)
    (hp : Priv G D h p) (he : ∀ u, Priv G D h u → u = p) :
    Best G (insert p (D.erase h)) ∧
    (∀ x, Hit G (insert p (D.erase h)) x ↔ Hit G D x) ∧ ¬ Active G D p := by
  let S := insert p (D.erase h)
  have pm : p ∈ S := mem_insert_self ..
  have ind : Ind G S := by
    rw [show S = D.erase h ∪ {p} by simp [S]]
    refine exInd B.ind ?_ ?_
    · intro x y xm ym a
      exact a.ne ((mem_singleton.mp xm).trans (mem_singleton.mp ym).symm)
    · intro x xm y ym a
      rw [mem_singleton.mp xm] at a
      exact hp.2 ym a
  have keep : ∀ x, Hit G D x → Hit G S x := by
    intro x hx
    by_contra hnx
    have pr := lostPriv (h := h) (S := S) (subset_insert ..)
      (.inr ⟨p, pm, hp.1⟩) hx hnx
    exact hnx (.inl (he x pr ▸ pm))
  have good : Good G S := ⟨ind, fun _ _ a => (B.ve a).imp (keep _) (keep _)⟩
  have sz : S.card = D.card := by
    have off : p ∉ D.erase h := fun m => privOff B.ind hh hp (mem_erase.mp m).2
    have pos : 0 < D.card := card_pos.mpr ⟨h, hh⟩
    rw [show S = insert p (D.erase h) by rfl, card_insert_of_notMem off, card_erase_of_mem hh]
    omega
  have m := H.tight B.toMin good sz
  have sub : covered G D ⊆ covered G S := by
    intro x xm
    exact mem_filter.mpr ⟨mem_univ _, keep _ (mem_filter.mp xm).2⟩
  have eq := eq_of_subset_of_card_le sub (B.max m)
  have back : ∀ x, Hit G S x → Hit G D x := by
    intro x xm
    have c : x ∈ covered G S := mem_filter.mpr ⟨mem_univ _, xm⟩
    rw [← eq] at c
    exact (mem_filter.mp c).2
  refine ⟨⟨m, fun _ n => eq ▸ B.max n⟩, fun x => ⟨back x, keep x⟩, ?_⟩
  rintro ⟨z, pz, nz⟩
  exact nz (back _ (.inr ⟨p, pm, pz.symm⟩))

end
end G7
