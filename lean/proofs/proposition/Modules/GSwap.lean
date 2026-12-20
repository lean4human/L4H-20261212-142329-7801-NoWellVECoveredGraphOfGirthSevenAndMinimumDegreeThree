import GSwapCore
import GShort

namespace G7
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {D S : Finset V} {h p q z d t : V}

theorem exVE (H : Hyp G) (B : Best G D)
    (sub : D.erase h ⊆ S) (cov : Hit G S h)
    (act : ∀ x, Priv G D h x → Active G D x → Hit G S x) : VE G S := by
  have main : ∀ x y, G.Adj x y → ¬ Hit G S x → ¬ Hit G S y → Hit G D x → False := by
    intro x y xy nx ny dx
    have xp := lostPriv sub cov dx nx
    by_cases dy : Hit G D y
    · exact H.girth.no3 xp.1 xy (lostPriv sub cov dy ny).1.symm
    exact nx (act x xp ⟨y, xy, dy⟩)
  intro x y xy
  by_contra! n
  rcases B.ve xy with dx | dy
  · exact main x y xy n.1 n.2 dx
  exact main y x xy.symm n.2 n.1 dy

theorem singleEffect (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hd : d ∈ D) (ne : d ≠ h) (ht : Priv G D d t)
    (pt : G.Adj p t) (x : V) :
    Priv G (insert t (D.erase d)) h x ↔ Priv G D h x ∧ x ≠ p := by
  have nh : h ≠ t := fun e => privOff B.ind hd ht (e ▸ hh)
  constructor
  · intro hx
    have xp : x ≠ p := by
      rintro rfl
      exact nh (hx.2 (mem_insert_self ..) pt.symm).symm
    refine ⟨⟨hx.1, ?_⟩, xp⟩
    intro y ym yx
    by_cases yd : y = d
    · subst y
      have xt : x ≠ t := fun e => ne (ht.2 hh (e ▸ hx.1)).symm
      have pd : p ≠ d := fun e => privOff B.ind hh hp (e.symm ▸ hd)
      exact (H.girth.no5 hp.1 pt ht.1.symm yx hx.1.symm nh pd xt.symm ne xp).elim
    exact hx.2 (mem_insert_of_mem (mem_erase.mpr ⟨yd, ym⟩)) yx
  · rintro ⟨hx, xp⟩
    refine ⟨hx.1, ?_⟩
    intro y ym yx
    rcases mem_insert.mp ym with rfl | m
    · exact (H.girth.no4 hp.1 pt yx hx.1.symm nh xp.symm).elim
    exact hx.2 (mem_erase.mp m).2 yx

private theorem uniqueLoss (H : Hyp G) (B : Best G D) (hh : h ∈ D)
    (hd : d ∈ D) {x y a b : V} (hx : Priv G D d x) (hy : Priv G D d y)
    (ha : Priv G D h a) (hb : Priv G D h b) (ax : G.Adj a x) (by' : G.Adj b y) : x = y := by
  by_contra xy
  have da : d ≠ a := fun e => privOff B.ind hh ha (e ▸ hd)
  have db : d ≠ b := fun e => privOff B.ind hh hb (e ▸ hd)
  have hx' : x ≠ h := fun e => privOff B.ind hd hx (e.symm ▸ hh)
  have hy' : y ≠ h := fun e => privOff B.ind hd hy (e.symm ▸ hh)
  by_cases ab : a = b
  · subst b
    exact H.girth.no4 hx.1 ax.symm by' hy.1.symm da xy
  exact H.girth.no6 hx.1 ax.symm ha.1.symm hb.1 by' hy.1.symm da hx' ab hy'.symm db.symm (Ne.symm xy)

theorem twoBlocked (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (ap : Active G D p) (aq : Active G D q) :
    ∃ u, Priv G D h u ∧ Active G D u ∧ Blocked G D h u := by
  let R := univ.filter fun x => Priv G D h x ∧ Active G D x
  have spec : ∀ x, x ∈ R ↔ Priv G D h x ∧ Active G D x := by simp [R]
  let S := D.erase h ∪ R
  have pm := (spec p).mpr ⟨hp, ap⟩
  have qm := (spec q).mpr ⟨hq, aq⟩
  have sz : D.card < S.card :=
    exLarge hh (fun x xm => privOff B.ind hh ((spec x).mp xm).1) pm qm ne
  have ind : Ind G S := by
    apply exInd B.ind
    · intro x y xm ym xy
      exact H.girth.no3 ((spec x).mp xm).1.1 xy ((spec y).mp ym).1.1.symm
    · intro x xm y ym yx
      exact ((spec x).mp xm).1.2 ym yx
  have ve : VE G S := by
    apply exVE H B (h := h) subset_union_left (.inr ⟨p, mem_union_right _ pm, hp.1⟩)
    exact fun x hx ax => .inl (mem_union_right _ ((spec x).mpr ⟨hx, ax⟩))
  by_contra n
  apply sz.ne
  apply H.eq B.toMin
  refine ⟨⟨ind, ve⟩, ?_⟩
  intro d dm
  rcases mem_union.mp dm with old | new
  · obtain ⟨dh, hd⟩ := mem_erase.mp old
    by_contra npriv
    have lost : ∀ x, Priv G D d x → ∃ a ∈ R, G.Adj a x := by
      intro x hx
      by_contra! none
      exact npriv ⟨x, privKeep hx none⟩
    obtain ⟨x, hx⟩ := B.priv hd
    obtain ⟨a, am, ax⟩ := lost x hx
    obtain ⟨ha, aa⟩ := (spec a).mp am
    apply n
    refine ⟨a, ha, aa, d, hd, dh, x, hx, ?_, ax⟩
    intro y hy
    obtain ⟨b, bm, by'⟩ := lost y hy
    exact uniqueLoss H B hh hd hy hx ((spec b).mp bm).1 ha by' ax
  · obtain ⟨hd, z, dz, nz⟩ := (spec d).mp new
    refine ⟨z, dz, ?_⟩
    intro y ym yz
    rcases mem_union.mp ym with a | a
    · exact (nz (.inr ⟨y, (mem_erase.mp a).2, yz.symm⟩)).elim
    by_contra yd
    have hz : h ≠ z := fun e => nz (.inl (e ▸ hh))
    exact H.girth.no4 ((spec y).mp a).1.1 yz dz.symm hd.1.symm hz yd

theorem twoUnblocked (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (he : ∀ x, Priv G D h x → x = p ∨ x = q)
    (ap : Active G D p) : ¬ Blocked G D h q := by
  rintro ⟨d, hd, dh, t, ht, only, qt⟩
  obtain ⟨B', hits, _⟩ := singleSwap H B hd ht only
  have effect := singleEffect H B hh hq hd dh ht qt
  have hm : h ∈ insert t (D.erase d) := mem_insert_of_mem (mem_erase.mpr ⟨dh.symm, hh⟩)
  have unique : ∀ x, Priv G (insert t (D.erase d)) h x → x = p := by
    intro x hx
    obtain ⟨old, nx⟩ := (effect x).mp hx
    exact (he x old).resolve_right nx
  have no := (singleSwap H B' hm ((effect p).mpr ⟨hp, ne⟩) unique).2.2
  obtain ⟨z, pz, nz⟩ := ap
  exact no ⟨z, pz, fun hz => nz ((hits z).mp hz)⟩

theorem twoInactive (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (he : ∀ x, Priv G D h x → x = p ∨ x = q)
    (ap : Active G D p) : ¬ Active G D q ∧ ¬ Blocked G D h q := by
  have nb := twoUnblocked H B hh hp hq ne he ap
  refine ⟨fun aq => ?_, nb⟩
  obtain ⟨u, hu, _, bu⟩ := twoBlocked H B hh hp hq ne ap aq
  rcases he u hu with rfl | rfl
  · exact twoUnblocked H B hh hq hp ne.symm (fun x hx => (he x hx).symm) aq bu
  exact nb bu

theorem twoUnique (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (he : ∀ x, Priv G D h x → x = p ∨ x = q)
    (pz : G.Adj p z) (hz : ¬ Hit G D z) :
    ∀ y, G.Adj p y → ¬ Hit G D y → y = z := by
  intro y py hy
  by_contra yz
  let S := D.erase h ∪ {p}
  have pm : p ∈ S := mem_union_right _ (mem_singleton_self _)
  have cov : Hit G S h := .inr ⟨p, pm, hp.1⟩
  have sub : D.erase h ⊆ S := subset_union_left
  have ind : Ind G S := by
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
    rw [show S = insert p (D.erase h) by simp [S], card_insert_of_notMem off,
      card_erase_of_mem hh]
    omega
  have bound := B.max (H.tight B.toMin ⟨ind, ve⟩ sz)
  have subset : insert y (insert z (covered G D)) ⊆ insert q (covered G S) := by
    intro x xm
    rcases mem_insert.mp xm with rfl | m
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, .inr ⟨p, pm, py.symm⟩⟩)
    rcases mem_insert.mp m with rfl | m'
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, .inr ⟨p, pm, pz.symm⟩⟩)
    by_cases xs : Hit G S x
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, xs⟩)
    rcases he x (lostPriv sub cov (mem_filter.mp m').2 xs) with rfl | rfl
    · exact (xs (.inl pm)).elim
    exact mem_insert_self ..
  have nz : z ∉ covered G D := fun zm => hz (mem_filter.mp zm).2
  have ny : y ∉ insert z (covered G D) := by
    intro ym
    exact hy (mem_filter.mp ((mem_insert.mp ym).resolve_left yz)).2
  have cmp := card_le_card subset
  rw [card_insert_of_notMem ny, card_insert_of_notMem nz] at cmp
  have le := card_insert_le q (covered G S)
  omega

private theorem exchangeLoss (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (pz : G.Adj p z) (hz : ¬ Hit G D z)
    (ha : ∀ x, Priv G D h x → Active G D x → x = p) :
    ∃ d ∈ D, d ≠ h ∧ ∀ x, Priv G D d x → G.Adj q x ∨ G.Adj z x := by
  let R : Finset V := {q,z}
  have spec : ∀ x, x ∈ R ↔ x = q ∨ x = z := by simp [R]
  have qm := (spec q).mpr (.inl rfl)
  have zm := (spec z).mpr (.inr rfl)
  have qz : q ≠ z := fun e => hz (.inr ⟨h, hh, e ▸ hq.1.symm⟩)
  have no : ¬ G.Adj q z := fun a => ne (ha q hq ⟨z, a, hz⟩).symm
  have qoff := privOff B.ind hh hq
  have zoff : z ∉ D := fun m => hz (.inl m)
  have off : ∀ x ∈ R, x ∉ D := by
    intro x xm
    rcases (spec x).mp xm with rfl | rfl
    · exact qoff
    exact zoff
  let S := D.erase h ∪ R
  have sz : D.card < S.card := exLarge hh off qm zm qz
  have ind : Ind G S := by
    apply exInd B.ind
    · intro x y xm ym xy
      rcases (spec x).mp xm with rfl | rfl <;> rcases (spec y).mp ym with rfl | rfl
      · exact xy.ne rfl
      · exact no xy
      · exact no xy.symm
      exact xy.ne rfl
    · intro x xm y ym yx
      rcases (spec x).mp xm with rfl | rfl
      · exact hq.2 ym yx
      exact (hz (.inr ⟨y, ym, yx.symm⟩)).elim
  have ve : VE G S := by
    apply exVE H B (h := h) subset_union_left (.inr ⟨q, mem_union_right _ qm, hq.1⟩)
    intro x hx ax
    rw [ha x hx ax]
    exact .inr ⟨z, mem_union_right _ zm, pz⟩
  by_contra n
  apply sz.ne
  apply H.eq B.toMin
  refine ⟨⟨ind, ve⟩, ?_⟩
  intro d dm
  rcases mem_union.mp dm with old | new
  · obtain ⟨dh, hd⟩ := mem_erase.mp old
    by_contra lost
    apply n
    refine ⟨d, hd, dh, ?_⟩
    intro x hx
    by_contra! neither
    apply lost
    refine ⟨x, privKeep hx ?_⟩
    intro a am
    rcases (spec a).mp am with rfl | rfl
    · exact neither.1
    exact neither.2
  · rcases (spec d).mp new with rfl | rfl
    · refine ⟨h, hq.1.symm, ?_⟩
      intro x xm xh
      rcases mem_union.mp xm with a | a
      · exact (B.ind (mem_erase.mp a).2 hh xh).elim
      rcases (spec x).mp a with rfl | rfl
      · rfl
      exact (hz (.inr ⟨h, hh, xh⟩)).elim
    · refine ⟨p, pz.symm, ?_⟩
      intro x xm xp
      rcases mem_union.mp xm with a | a
      · exact ((mem_erase.mp a).1 (hp.2 (mem_erase.mp a).2 xp)).elim
      rcases (spec x).mp a with rfl | rfl
      · exact (H.girth.no3 hq.1 xp hp.1.symm).elim
      rfl

theorem twoPoint (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (pz : G.Adj p z) (hz : ¬ Hit G D z)
    (ha : ∀ x, Priv G D h x → Active G D x → x = p) (nb : ¬ Blocked G D h q) :
    ∃ d ∈ D, d ≠ h ∧ ∃ u t, Priv G D d u ∧ Priv G D d t ∧ u ≠ t ∧
      (∀ x, Priv G D d x → x = t ∨ x = u) ∧ G.Adj q u ∧ G.Adj z t ∧
      ¬ Active G D u ∧ ¬ Blocked G D d u ∧
      (∀ y, G.Adj t y → ¬ Hit G D y → y = z) := by
  obtain ⟨d, hd, dh, losses⟩ := exchangeLoss H B hh hp hq ne pz hz ha
  have unique : ∀ v, v ∉ D → ∀ x y, Priv G D d x → Priv G D d y →
      G.Adj v x → G.Adj v y → x = y := by
    intro v vm x y hx hy vx vy
    by_contra xy
    exact H.girth.no4 hx.1 vx.symm vy hy.1.symm (fun e => vm (e ▸ hd)) xy
  have uq := unique q (privOff B.ind hh hq)
  have uz := unique z (fun m => hz (.inl m))
  obtain ⟨a, ha'⟩ := B.priv hd
  have hasQ : ∃ u, Priv G D d u ∧ G.Adj q u := by
    by_contra! none
    have allz := fun x hx => (losses x hx).resolve_left (none x hx)
    have only := fun x hx => uz x a hx ha' (allz x hx) (allz a ha')
    exact (singleSwap H B hd ha' only).2.2 ⟨z, (allz a ha').symm, hz⟩
  obtain ⟨u, hu, qu⟩ := hasQ
  have hasT : ∃ t, Priv G D d t ∧ G.Adj z t ∧ u ≠ t := by
    by_contra n
    apply nb
    refine ⟨d, hd, dh, u, hu, ?_, qu⟩
    intro x hx
    rcases losses x hx with qx | zx
    · exact uq x u hx hu qx qu
    by_contra xu
    exact n ⟨x, hx, zx, Ne.symm xu⟩
  obtain ⟨t, ht, zt, ut⟩ := hasT
  have he : ∀ x, Priv G D d x → x = t ∨ x = u := by
    intro x hx
    exact (losses x hx).symm.imp (uz x t hx ht · zt) (uq x u hx hu · qu)
  obtain ⟨au, bu⟩ := twoInactive H B hd ht hu ut.symm he ⟨z, zt.symm, hz⟩
  exact ⟨d, hd, dh, u, t, hu, ht, ut, he, qu, zt, au, bu,
    twoUnique H B hd ht hu ut.symm he zt.symm hz⟩

end
end G7
