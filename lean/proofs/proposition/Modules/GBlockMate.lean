import GBlockStart

namespace G7.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

theorem Env.save4 (K : Env G D) {T : Finset V} (p : Batch G D T {A,B,C,E} T)
    (ab : A ≠ B) (ac : A ≠ C) (ae : A ≠ E) (bc : B ≠ C) (be : B ≠ E) (ce : C ≠ E)
    (hF : F ∈ D) (af : A ≠ F) (bf : B ≠ F) (cf : C ≠ F) (ef : E ≠ F)
    (hf : Full G T F) (lt : T.card ≤ 4) : False := by
  have hcard : ({A,B,C,E} : Finset V).card = 4 := by simp [ab,ac,ae,bc,be,ce]
  have hn : F ∉ ({A,B,C,E} : Finset V) := by simp [af.symm,bf.symm,cf.symm,ef.symm]
  refine K.save p (subset_insert F _) (insert_subset hF p.sub) ?_ ?_
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact .inr hf
    · exact .inl h
  · rw [card_insert_of_notMem hn,hcard]; omega

theorem card4 (a b c x : V) : ({a,b,c,x} : Finset V).card ≤ 4 := by
  have h := card_insert_le a ({b,c,x} : Finset V)
  have k := card_insert_le b ({c,x} : Finset V)
  have m := card_insert_le c ({x} : Finset V)
  rw [card_singleton] at m
  omega

theorem Triple.full {T : Finset V} (p : Triple G D E α β γ)
    (i : Hit G T α) (j : Hit G T β) (k : Hit G T γ) : Full G T E := by
  intro u hu
  rcases p.all u hu with rfl|rfl|rfl
  · exact i
  · exact j
  · exact k

theorem Env.crossed (K : Env G D) (r : Tri G D A B C a b x z y t)
    (pw : Pt G D C w) (yw : y ≠ w) (tw : t ≠ w)
    (p : Triple G D E α β γ) (q : Triple G D F δ ε φ)
    (zα : G.Adj z α) (wβ : G.Adj w β) (aγ : G.Adj a γ)
    (bδ : G.Adj b δ) (wε : G.Adj w ε) (xφ : G.Adj x φ) : False := by
  let T : Finset V := {a,z,w,δ}
  have ra := K.one r.e.p (show a ∈ T by simp [T])
  have rb := K.one r.g.p (show z ∈ T by simp [T])
  have rc := K.one pw (show w ∈ T by simp [T])
  have rf := K.one q.p (show δ ∈ T by simp [T])
  have ea := Edge.mk r.e.p p.r aγ
  have eb := Edge.mk r.g.p p.p zα
  have ec := Edge.mk pw p.q wβ
  have fa := Edge.mk r.f.p q.p bδ
  have fb := Edge.mk r.e.q q.r xφ
  have fc := Edge.mk pw q.q wε
  have c₁ := K.cross ra rb r.e (.inr (by simpa using r.xz)) (.inl (.inl (by simp [T])))
  have c₂ := K.cross ra rc r.f (.inr (by simpa using yw))
    (.inl (.inr ⟨δ,by simp [T],bδ⟩))
  have c₃ := K.cross ra rf fa (.inl (by simpa using r.ab.symm)) (.inr (.inl (by simp [T])))
  have c₄ := K.cross rb rc r.g (.inr (by simpa using tw)) (.inl (.inl (by simp [T])))
  have c₅ := K.cross rb rf fb (.inl (by simpa using r.xz))
    (.inl (.inr ⟨a,by simp [T],r.e.adj.symm⟩))
  have c₆ := K.cross rc rf fc (.inr (by simpa using q.pq.symm)) (.inl (.inl (by simp [T])))
  have h : Batch G D T {A,B,C,F} T := by
    simpa only [singleton_union,T] using
      ra.join (rb.join (rc.join rf c₆) (c₄.join c₅)) (c₁.join (c₂.join c₃))
  exact K.save4 h (K.sep r.e) (K.sep r.f) (K.sep fa) (K.sep r.g) (K.sep fb)
    (K.sep fc) p.p.mem (K.sep ea) (K.sep eb) (K.sep ec) (K.fork fa ea r.ab.symm)
    (p.full (.inr ⟨z,by simp [T],zα.symm⟩) (.inr ⟨w,by simp [T],wβ.symm⟩)
      (.inr ⟨a,by simp [T],aγ.symm⟩)) (card4 _ _ _ _)

theorem Triple.flip (p : Triple G D E α β γ) : Triple G D E γ α β :=
  ⟨p.r,p.p,p.q,p.pr.symm,p.qr.symm,p.pq,by intro i hi; have := p.all i hi; tauto⟩

theorem Triple.swap (p : Triple G D E α β γ) : Triple G D E α γ β :=
  ⟨p.p,p.r,p.q,p.pr,p.pq,p.qr.symm,by intro i hi; have := p.all i hi; tauto⟩

theorem Env.mate (K : Env G D) (r : Tri G D A B C a b x z y t)
    (pw : Pt G D C w) (yw : y ≠ w) (tw : t ≠ w) :
    ∃ E u v l, Triple G D E u v l ∧ G.Adj b u ∧ G.Adj z v ∧ G.Adj w l := by
  obtain ⟨E,i,j,k,p,zi,wj,ak|bk⟩ := K.known r.e r.f r.ab r.g.p pw r.xz yw r.g
    (.inl r.xz) (.inr r.yt) (.inr tw) (.inl (.inl (by simp)))
  · obtain ⟨F,o,m,n,q,bo,wm,xn|zn⟩ := K.known r.e.rev r.g r.xz r.f.p pw r.ab tw r.f
      (.inl r.ab) (.inr r.yt.symm) (.inr yw) (.inl (.inl (by simp)))
    · exact (K.crossed r pw yw tw p q zi wj ak bo wm xn).elim
    · exact ⟨F,o,n,m,q.swap,bo,zn,wm⟩
  · exact ⟨E,k,i,j,p.flip,bk,zi,wj⟩

end
end G7.Block
