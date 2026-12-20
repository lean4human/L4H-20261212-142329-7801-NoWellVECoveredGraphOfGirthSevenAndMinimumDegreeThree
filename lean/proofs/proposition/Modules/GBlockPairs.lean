import GBlockMate

namespace G7.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

theorem Env.save6 (K : Env G D) {T : Finset V} (p : Batch G D T {A,B,C,E} T)
    (ab : A ≠ B) (ac : A ≠ C) (ae : A ≠ E) (bc : B ≠ C) (be : B ≠ E) (ce : C ≠ E)
    (hF : F ∈ D) (af : A ≠ F) (bf : B ≠ F) (cf : C ≠ F) (ef : E ≠ F)
    (hJ : J ∈ D) (aj : A ≠ J) (bj : B ≠ J) (cj : C ≠ J) (ej : E ≠ J) (fj : F ≠ J)
    (hf : Full G T F) (hj : Full G T J) (lt : T.card ≤ 5) : False := by
  have hcard : ({A,B,C,E} : Finset V).card = 4 := by simp [ab,ac,ae,bc,be,ce]
  have hn : F ∉ ({A,B,C,E} : Finset V) := by simp [af.symm,bf.symm,cf.symm,ef.symm]
  have hm : J ∉ ({F,A,B,C,E} : Finset V) := by simp [aj.symm,bj.symm,cj.symm,ej.symm,fj.symm]
  refine K.save p (subset_trans (subset_insert F _) (subset_insert J _))
    (insert_subset hJ (insert_subset hF p.sub)) ?_ ?_
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact .inr hj
    rcases mem_insert.mp hi with rfl|hi
    · exact .inr hf
    · exact .inl hi
  · rw [card_insert_of_notMem hm,card_insert_of_notMem hn,hcard]; omega

theorem card5 (a b c x y : V) : ({a,b,c,x,y} : Finset V).card ≤ 5 :=
  (card_insert_le a _).trans (Nat.add_le_add_right (card4 b c x y) 1)

theorem Env.single (K : Env G D) (r : Tri G D A B C a b x z y t)
    (pw : Pt G D C w) (yw : y ≠ w) (tw : t ≠ w)
    (p : Triple G D E α β γ) (q : Triple G D F δ ε φ)
    (bα : G.Adj b α) (zβ : G.Adj z β) (wγ : G.Adj w γ)
    (bδ : G.Adj b δ) (zε : G.Adj z ε) (wφ : G.Adj w φ) : E = F := by
  by_contra ef
  let T : Finset V := {a,b,z,w}
  let L : Finset V := {A,B,C}
  have ra := K.two r.e.p r.f.p (show a ∈ T by simp [T])
  have rb := K.one r.g.p (show z ∈ T by simp [T])
  have rc := K.one pw (show w ∈ T by simp [T])
  have c₁ := K.cross ra rb r.e (.inr (by simpa using r.xz)) (.inl (.inl (by simp [T])))
  have c₂ := K.cross ra rc r.f (.inr (by simpa using yw)) (.inl (.inl (by simp [T])))
  have c₃ := K.cross rb rc r.g (.inr (by simpa using tw)) (.inl (.inl (by simp [T])))
  have P : Batch G D T L T := by
    simpa only [singleton_union,insert_union,T,L] using ra.join (rb.join rc c₃) (c₁.join c₂)
  have hf : Full G T F :=
    q.full (.inr ⟨b,by simp [T],bδ.symm⟩) (.inr ⟨z,by simp [T],zε.symm⟩)
      (.inr ⟨w,by simp [T],wφ.symm⟩)
  have he : Full G T E :=
    p.full (.inr ⟨b,by simp [T],bα.symm⟩) (.inr ⟨z,by simp [T],zβ.symm⟩)
      (.inr ⟨w,by simp [T],wγ.symm⟩)
  refine K.save P (subset_trans (subset_insert E _) (subset_insert F _))
    (insert_subset q.p.mem (insert_subset p.p.mem P.sub)) ?_ ?_
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact .inr hf
    rcases mem_insert.mp hi with rfl|hi
    · exact .inr he
    · exact .inl hi
  · have ea := K.sep (Edge.mk r.f.p p.p bα).rev
    have eb := K.sep (Edge.mk r.g.p p.q zβ).rev
    have ec := K.sep (Edge.mk pw p.r wγ).rev
    have fa := K.sep (Edge.mk r.f.p q.p bδ).rev
    have fb := K.sep (Edge.mk r.g.p q.q zε).rev
    have fc := K.sep (Edge.mk pw q.r wφ).rev
    have hc : ({F,E,A,B,C} : Finset V).card = 5 := by
      simp [ea,eb,ec,fa,fb,fc,Ne.symm ef,K.sep r.e,K.sep r.f,K.sep r.g]
    dsimp [L]
    rw [hc]
    exact Nat.lt_succ_of_le (card4 a b z w)

theorem Env.noSide (K : Env G D) (p : Pt G D E α) (q : Pt G D F δ)
    (ha : G.Adj a α) (hd : G.Adj a δ) (pa : Pt G D A a) (af : A ≠ F) (ef : E ≠ F)
    (i : V) (hi : G.Adj F i) : ¬ G.Adj α i := by
  intro h
  by_cases he : i = δ
  · subst i
    exact K.no3 ha h hd.symm
  exact K.no5 ha h hi.symm q.adj hd.symm
    (K.diff pa ⟨q.mem,hi⟩ af)
    (K.nc p q.mem) he (K.nc pa q.mem).symm (K.diff q p ef.symm)

end
end G7.Block
