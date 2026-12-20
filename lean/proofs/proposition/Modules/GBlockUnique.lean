import GBlockPairs

namespace G7.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

theorem Env.onlyThird (K : Env G D) (p : Triple G D C y t w) (q : Triple G D E u v l)
    (b₁ : Pt G D A b) (z₁ : Pt G D B z)
    (by' : G.Adj b y) (bu : G.Adj b u) (zt : G.Adj z t) (zv : G.Adj z v)
    (ce : C ≠ E) (h : ¬G.Adj w l) :
    ∀ i j, G.Adj C i → G.Adj E j → ¬ G.Adj i j := by
  intro i j hi hj he
  rcases p.all i hi with rfl|rfl|rfl
  · exact K.noSide p.p q.p by' bu b₁ (K.sep ⟨b₁,q.p,bu⟩) ce j hj he
  · exact K.noSide p.q q.q zt zv z₁ (K.sep ⟨z₁,q.q,zv⟩) ce j hj he
  rcases q.all j hj with rfl|rfl|rfl
  · exact K.noSide q.p p.p bu by' b₁ (K.sep ⟨b₁,p.p,by'⟩) ce.symm i hi he.symm
  · exact K.noSide q.q p.q zv zt z₁ (K.sep ⟨z₁,p.q,zt⟩) ce.symm i hi he.symm
  · exact h he

theorem Env.paired (K : Env G D) (r : Tri G D A B C a b x z y t)
    (p : Triple G D C y t w) (q : Triple G D E u v l)
    (bu : G.Adj b u) (zv : G.Adj z v) (ce : C ≠ E) : G.Adj w l := by
  by_contra h
  have no := K.onlyThird p q r.f.p r.g.p r.f.adj bu r.g.adj zv ce h
  have ae := Edge.mk r.f.p q.p bu
  have be := Edge.mk r.g.p q.q zv
  have s : Tri G D A B E a b x z u v := ⟨r.e,ae,be,r.ab,r.xz,q.pq⟩
  obtain ⟨F,i,j,k,f,bi,zj,wk⟩ := K.mate r p.r p.pr p.qr
  obtain ⟨J,m,n,o,g,bm,zn,lo⟩ := K.mate s q.r q.pr q.qr
  have af := Edge.mk r.f.p f.p bi
  have bf := Edge.mk r.g.p f.q zj
  have cf := Edge.mk p.r f.r wk
  have aj := Edge.mk r.f.p g.p bm
  have bj := Edge.mk r.g.p g.q zn
  have ej := Edge.mk q.r g.r lo
  have ef : E ≠ F := by
    rintro rfl
    exact no _ _ p.r.adj f.r.adj wk
  have cj : C ≠ J := by
    rintro rfl
    exact no _ _ g.r.adj q.r.adj lo.symm
  have fj : F ≠ J := by
    rintro rfl
    have im := (K.uniq af aj).2
    have jn := (K.uniq bf bj).2
    subst m n
    have ko : k = o := by
      rcases f.all _ g.r.adj with hi|hj|hk
      · exact (g.pr hi.symm).elim
      · exact (g.qr hj.symm).elim
      · exact hk.symm
    subst o
    exact ce (K.single ⟨r.e,af,bf,r.ab,r.xz,f.pq⟩ f.r f.pr f.qr
      p q r.f.adj r.g.adj wk.symm bu zv lo.symm)
  let T : Finset V := {a,b,z,w,l}
  have ra := K.two r.e.p r.f.p (show a ∈ T by simp [T])
  have rb := K.one r.g.p (show z ∈ T by simp [T])
  have rc := K.one p.r (show w ∈ T by simp [T])
  have re := K.one q.r (show l ∈ T by simp [T])
  have c₁ := K.cross ra rb r.e (.inr (by simpa using r.xz)) (.inl (.inl (by simp [T])))
  have c₂ := K.cross ra rc r.f (.inr (by simpa using p.pr)) (.inl (.inl (by simp [T])))
  have c₃ := K.cross ra re ae (.inr (by simpa using q.pr)) (.inl (.inl (by simp [T])))
  have c₄ := K.cross rb rc r.g (.inr (by simpa using p.qr)) (.inl (.inl (by simp [T])))
  have c₅ := K.cross rb re be (.inr (by simpa using q.qr)) (.inl (.inl (by simp [T])))
  have P : Batch G D T {A,B,C,E} T := by
    simpa only [singleton_union,insert_union,T] using
      ra.join (rb.join (rc.join re (apart rc re no)) (c₄.join c₅)) (c₁.join (c₂.join c₃))
  exact K.save6 P (K.sep r.e) (K.sep r.f) (K.sep ae) (K.sep r.g) (K.sep be) ce
    f.p.mem (K.sep af) (K.sep bf) (K.sep cf) ef
    g.p.mem (K.sep aj) (K.sep bj) cj (K.sep ej) fj
    (f.full (.inr ⟨b,by simp [T],bi.symm⟩) (.inr ⟨z,by simp [T],zj.symm⟩)
      (.inr ⟨w,by simp [T],wk.symm⟩))
    (g.full (.inr ⟨b,by simp [T],bm.symm⟩) (.inr ⟨z,by simp [T],zn.symm⟩)
      (.inr ⟨l,by simp [T],lo.symm⟩)) (card5 _ _ _ _ _)

end
end G7.Block
