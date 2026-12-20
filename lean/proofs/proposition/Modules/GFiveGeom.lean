import GFiveBase

namespace G7
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
    {e d f te td tf e0 e3 d2 d5 f1 f5 x y : V}

namespace FiveData

variable (P : FiveData G c K e d f te td tf e0 e3 d2 d5 f1 f5)
include P

theorem dne (H : Hyp G) : d ≠ e := by
  intro h
  exact H.girth.no3 P.lhs.inner.2.1 P.de (h.symm ▸ P.mid.inner.2.1.symm)

theorem enf (H : Hyp G) : e ≠ f := by
  intro h
  exact H.girth.no3 P.mid.inner.2.1 P.ef (h.symm ▸ P.rhs.inner.2.1.symm)

theorem dnf (H : Hyp G) : d ≠ f := by
  intro h
  have a := P.clean.contact_far H (P.clean.ext P.lhs.mem) P.lhs.left.1 P.rhs.left.1
    P.lhs.left.2.1 (h.symm ▸ P.rhs.left.2.1)
  exact (by unfold Far; decide : ¬ ((2 : Fin 7) = 1 ∨ Far 2 1)) a

theorem tneq (H : Hyp G) : td ≠ tf := by
  intro h
  exact P.dnf H (P.rhs.inner.2.2 P.lhs.mem (h ▸ P.lhs.inner.2.1))

omit P in
private theorem adjacent_no_common (H : Hyp G) (C : Clean G c K)
    (dm : d ∈ K) (em : e ∈ K) (dt : Priv G K d td) (et : Priv G K e te)
    (de : G.Adj td te) (dx : G.Adj d x) (ex : G.Adj e x) : False := by
  have dn : d ≠ e := fun eq => H.girth.no3 dt.1 de (eq.symm ▸ et.1.symm)
  exact H.girth.no5 dt.1 de et.1.symm ex dx.symm
    (fun eq => privOff C.ind em et (eq ▸ dm))
    (fun eq => privOff C.ind dm dt (eq.symm ▸ em))
    (fun eq => dn (et.2 dm (eq.symm ▸ dx))) dn.symm
    (fun eq => dn (dt.2 em (eq ▸ ex)).symm)

theorem noDE (H : Hyp G) (dx : G.Adj d x) (ex : G.Adj e x) : False :=
  adjacent_no_common H P.clean P.lhs.mem P.mid.mem P.lhs.inner.2 P.mid.inner.2 P.de dx ex

theorem noEF (H : Hyp G) (ex : G.Adj e x) (fx : G.Adj f x) : False :=
  adjacent_no_common H P.clean P.mid.mem P.rhs.mem P.mid.inner.2 P.rhs.inner.2 P.ef ex fx

theorem noDF (H : Hyp G) (dx : G.Adj d x) (fx : G.Adj f x) : False :=
  H.girth.no6 P.lhs.inner.2.1 P.de P.ef P.rhs.inner.2.1.symm fx dx.symm
    (fun eq => privOff P.clean.ind P.mid.mem P.mid.inner.2 (eq ▸ P.lhs.mem))
    (P.tneq H)
    (fun eq => privOff P.clean.ind P.mid.mem P.mid.inner.2 (eq.symm ▸ P.rhs.mem))
    (fun eq => P.dnf H (P.rhs.inner.2.2 P.lhs.mem (eq.symm ▸ dx)))
    (P.dnf H).symm
    (fun eq => P.dnf H (P.lhs.inner.2.2 P.rhs.mem (eq ▸ fx)).symm)

omit P in
private theorem noCross (H : Hyp G) (C : Clean G c K) (em : e ∈ K) (fm : f ∈ K)
    (et : InnerPriv G c K e te) (ft : InnerPriv G c K f tf)
    {i : Fin 7} (a : Exclusive G c K f i x) (de : G.Adj td te) (ef : G.Adj te tf)
    (ne : td ≠ tf) (off : td ∉ K) : ¬ G.Adj td x := by
  intro tx
  exact H.girth.no5 de ef ft.2.1.symm a.2.1 tx.symm ne
    (fun eq => privOff C.ind em et.2 (eq.symm ▸ fm))
    (fun eq => ft.1.2 i (eq.symm ▸ a.1.2))
    (fun eq => off (eq ▸ fm))
    (fun eq => et.1.2 i (eq ▸ a.1.2))

theorem td_f (H : Hyp G) {i : Fin 7} (fx : Exclusive G c K f i x) : ¬ G.Adj td x :=
  noCross H P.clean P.mid.mem P.rhs.mem P.mid.inner P.rhs.inner fx P.de P.ef (P.tneq H)
    (privOff P.clean.ind P.lhs.mem P.lhs.inner.2)

theorem tf_d (H : Hyp G) : ¬ G.Adj tf d5 :=
  noCross H P.clean P.mid.mem P.lhs.mem P.mid.inner P.lhs.inner P.lhs.right
    P.ef.symm P.de.symm (P.tneq H).symm (privOff P.clean.ind P.rhs.mem P.rhs.inner.2)

theorem independent (H : Hyp G) : Ind G (fiveSet c K e d f d5 tf) := by
  have sub : remThree K e d f ⊆ K := fun _ m => (remThree_mem.mp m).2.2.2
  have ii : Ind G (remThree K e d f) := fun _ _ a b => P.clean.ind (sub a) (sub b)
  have cycle : ∀ i : Fin 7, i ≠ 5 → ∀ x ∈ insert d5 (insert tf (remThree K e d f)),
      ¬ G.Adj (c i) x := by
    intro i ne x xm
    rcases mem_insert.mp xm with rfl | m
    · exact fun ad => ne (P.clean.rim_unique H ⟨P.lhs.right.1.1, ad⟩ P.lhs.right.1)
    rcases mem_insert.mp m with rfl | m'
    · exact P.rhs.inner.1.2 i
    exact (P.clean.ext (sub m')).2 i
  unfold fiveSet
  apply ind_cons
  · apply ind_cons
    · apply ind_cons
      · exact ind_cons ii fun _ m a => (remThree_mem.mp m).1 (P.rhs.inner.2.2 (sub m) a.symm)
      intro x xm ad
      rcases mem_insert.mp xm with rfl | m
      · exact P.tf_d H ad.symm
      exact (remThree_mem.mp m).2.1 (P.lhs.right.2.2 (sub m) ad.symm)
    exact cycle 3 (by decide)
  intro x xm
  rcases mem_insert.mp xm with rfl | m
  · rw [P.clean.edge]
    unfold Link
    decide
  exact cycle 0 (by decide) _ m

theorem smaller (H : Hyp G) : ((fiveSet c K e d f d5 tf)).card < (pair c K 0).card := by
  have dm : d ∈ K.erase e := mem_erase.mpr ⟨P.dne H, P.lhs.mem⟩
  have fm : f ∈ (K.erase e).erase d :=
    mem_erase.mpr ⟨(P.dnf H).symm, mem_erase.mpr ⟨(P.enf H).symm,P.rhs.mem⟩⟩
  have epos := card_pos.mpr ⟨e,P.mid.mem⟩
  have dpos := card_pos.mpr ⟨d,dm⟩
  have fpos := card_pos.mpr ⟨f,fm⟩
  have ecard := card_erase_of_mem P.mid.mem
  have dcard := card_erase_of_mem dm
  have fcard : (remThree K e d f).card = ((K.erase e).erase d).card - 1 :=
    card_erase_of_mem fm
  have ht := card_insert_le tf (remThree K e d f)
  have hb := card_insert_le d5 (insert tf (remThree K e d f))
  have h3 := card_insert_le (c 3) (insert d5 (insert tf (remThree K e d f)))
  have h0 := card_insert_le (c 0) (insert (c 3) (insert d5 (insert tf (remThree K e d f))))
  rw [P.clean.pairCard, fiveSet]
  omega

end FiveData
end
end G7
