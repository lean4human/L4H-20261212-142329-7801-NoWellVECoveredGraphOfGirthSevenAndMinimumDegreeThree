import GBlockUnique

namespace G7.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

theorem Env.outer (K : Env G D) (r : Tri G D A B C a b x z y t)
    (h : Triple G D B x z s) (p : Triple G D C y t w) (q : Triple G D J u v l)
    (bu : G.Adj b u) (zv : G.Adj z v) (wl : G.Adj w l) :
    ∃ E α β γ, Triple G D E α β γ ∧ G.Adj a α ∧ G.Adj v β ∧ G.Adj s γ ∧
      (G.Adj y γ ∨ G.Adj w γ) := by
  have aj := Edge.mk r.f.p q.p bu
  have bj := Edge.mk r.g.p q.q zv
  have cj := Edge.mk p.r q.r wl
  obtain ⟨E,i,j,k,e,ai,vj,g⟩ := K.known r.f.rev cj p.pr r.e.p q.q r.ab.symm
    q.qr.symm aj (.inr q.pq.symm) (.inl r.ab) (.inl r.ab.symm)
    (.inl (.inr ⟨y,by simp,r.f.adj⟩))
  have be : B ≠ E := by
    rcases g with gy|gw
    · exact K.fork r.g.rev ⟨p.p,e.r,gy⟩ p.pq.symm
    · exact K.fork r.g.rev ⟨p.r,e.r,gw⟩ p.qr
  have tr : Tri G D A J B b a u v x z := ⟨aj,r.e,bj.rev,r.ab.symm,q.pq,r.xz⟩
  exact ⟨E,i,j,k,e,ai,vj,K.paired tr h e ai vj be,g⟩

theorem Env.finalSave (K : Env G D) (r : Tri G D A B C a b x z y t)
    (h : Triple G D B x z s) (p : Triple G D C y t w) (q : Triple G D J u v l)
    (bu : G.Adj b u) (zv : G.Adj z v) (wl : G.Adj w l)
    (e : Triple G D E α β γ) (f : Triple G D F δ ε φ)
    (aα : G.Adj a α) (vβ : G.Adj v β) (sγ : G.Adj s γ) (wγ : G.Adj w γ)
    (aδ : G.Adj a δ) (tε : G.Adj t ε) (sφ : G.Adj s φ) (uφ : G.Adj u φ) :
    False := by
  have aj := Edge.mk r.f.p q.p bu
  have bj := Edge.mk r.g.p q.q zv
  have cj := Edge.mk p.r q.r wl
  have ae := Edge.mk r.e.p e.p aα
  have af := Edge.mk r.e.p f.p aδ
  have je := Edge.mk q.q e.q vβ
  have jf := Edge.mk q.p f.r uφ
  have be := Edge.mk h.r e.r sγ
  have bf := Edge.mk h.r f.r sφ
  have ce := Edge.mk p.r e.r wγ
  have cf := Edge.mk p.q f.q tε
  have ef := K.fork ce cf p.qr.symm
  have nb : ¬ G.Adj β ε := by
    intro he
    exact K.no5 vβ he tε.symm r.g.adj.symm zv
      (K.diff q.q f.q (K.sep jf)) (K.diff e.q p.q (K.sep ce.rev))
      (K.diff f.q r.g.p (K.sep bf.rev)) (K.diff p.q q.q (K.sep cj))
      (K.diff r.g.p e.q (K.sep be))
  have ne := K.onlyThird e.swap f.swap r.e.p h.r aα aδ sγ sφ ef nb
  let T : Finset V := {a,b,v,γ,ε}
  have ra := K.two r.e.p r.f.p (show a ∈ T by simp [T])
  have rj := K.one q.q (show v ∈ T by simp [T])
  have re := K.one e.r (show γ ∈ T by simp [T])
  have rf := K.one f.q (show ε ∈ T by simp [T])
  have c₁ := K.cross ra rj aj (.inr (by simpa using q.pq)) (.inl (.inl (by simp [T])))
  have c₂ := K.cross ra re ae (.inr (by simpa using e.pr)) (.inl (.inl (by simp [T])))
  have c₃ := K.cross ra rf af (.inr (by simpa using f.pq)) (.inl (.inl (by simp [T])))
  have c₄ := K.cross rj re je (.inr (by simpa using e.qr)) (.inl (.inl (by simp [T])))
  have c₅ := K.cross rj rf jf (.inl (by simpa using q.pq)) (.inl (.inr ⟨b,by simp [T],bu.symm⟩))
  have P : Batch G D T {A,J,E,F} T := by
    simpa only [singleton_union,insert_union,T] using
      ra.join (rj.join (re.join rf (apart re rf ne)) (c₄.join c₅)) (c₁.join (c₂.join c₃))
  exact K.save6 P (K.sep aj) (K.sep ae) (K.sep af) (K.sep je) (K.sep jf) ef
    h.p.mem (K.sep r.e) (K.sep bj.rev) (K.sep be.rev) (K.sep bf.rev)
    p.p.mem (K.sep r.f) (K.sep cj.rev) (K.sep ce.rev) (K.sep cf.rev) (K.sep r.g)
    (h.full (.inr ⟨a,by simp [T],r.e.adj.symm⟩) (.inr ⟨v,by simp [T],zv⟩)
      (.inr ⟨γ,by simp [T],sγ⟩))
    (p.full (.inr ⟨b,by simp [T],r.f.adj.symm⟩) (.inr ⟨ε,by simp [T],tε⟩)
      (.inr ⟨γ,by simp [T],wγ⟩)) (card5 _ _ _ _ _)

end
end G7.Block
