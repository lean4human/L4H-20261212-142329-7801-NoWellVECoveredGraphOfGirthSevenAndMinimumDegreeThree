import GBlockExchange

namespace G7.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

structure Tri (G : SimpleGraph V) (D : Finset V) (A B C a b x z y t : V) : Prop where
  e : Edge G D A B a x
  f : Edge G D A C b y
  g : Edge G D B C z t
  ab : a ≠ b
  xz : x ≠ z
  yt : y ≠ t

theorem Tri.rot (r : Tri G D A B C a b x z y t) : Tri G D B C A z x t y a b :=
  ⟨r.g,r.e.rev,r.f.rev,r.xz.symm,r.yt.symm,r.ab⟩

theorem Tri.turn (r : Tri G D A B C a b x z y t) : Tri G D B A C x z a b t y :=
  ⟨r.e.rev,r.g,r.f,r.xz,r.ab,r.yt.symm⟩

def Found (G : SimpleGraph V) (D : Finset V) :=
  ∃ A B C a b x z y t, Tri G D A B C a b x z y t

theorem Env.known (K : Env G D) (e : Edge G D A B a x)
    (f : Edge G D A C b y) (ab : a ≠ b) (pz : Pt G D B z) (pw : Pt G D C w)
    (xz : x ≠ z) (yw : y ≠ w) (g : Edge G D B C u v)
    (h₁ : x ≠ u ∨ w ≠ v) (h₂ : z ≠ u ∨ y ≠ v) (h₃ : u ≠ z ∨ v ≠ w)
    (hc : Hit G {a,b,z,w} u ∨ Hit G {a,b,z,w} v) :
    ∃ E α β γ, Triple G D E α β γ ∧ G.Adj z α ∧ G.Adj w β ∧
      (G.Adj a γ ∨ G.Adj b γ) := by
  apply K.exchange e f ab pz pw xz yw
  · intro h
    have hh := K.uniq (Edge.mk e.q pw h) g
    exact h₁.elim (· hh.1) (· hh.2)
  · intro h
    have hh := K.uniq (Edge.mk pz f.q h.symm) g
    exact h₂.elim (· hh.1) (· hh.2)
  · exact K.cross (K.one pz (by simp)) (K.one pw (by simp)) g (by simpa using h₃) hc

theorem toFound (e : Edge G D A B a x)
    (f : Edge G D A C b y) (ab : a ≠ b) (pz : Pt G D B z) (pw : Pt G D C w)
    (xz : x ≠ z) (yw : y ≠ w)
    (h : ∃ E α β γ, Triple G D E α β γ ∧ G.Adj z α ∧ G.Adj w β ∧
      (G.Adj a γ ∨ G.Adj b γ)) : Found G D := by
  obtain ⟨E,i,j,k,tri,zi,wj,he⟩ := h
  rcases he with h|h
  · exact ⟨A,C,E,b,a,y,w,k,j,f,⟨e.p,tri.r,h⟩,⟨pw,tri.q,wj⟩,ab.symm,yw,tri.qr.symm⟩
  · exact ⟨A,B,E,a,b,x,z,k,i,e,⟨f.p,tri.r,h⟩,⟨pz,tri.p,zi⟩,ab,xz,tri.pr.symm⟩

theorem Env.extendEdge (K : Env G D) (pa : Pt G D A a) :
    ∃ B x, Edge G D A B a x := by
  obtain ⟨i,j,_,hi,hj,_,ij,_,_⟩ := K.h.deg a
  have ht : ∃ x, G.Adj a x ∧ x ≠ A := by
    by_cases h : i = A
    · exact ⟨j,hj,fun e => ij (h.trans e.symm)⟩
    exact ⟨i,hi,h⟩
  obtain ⟨x,hx,ne⟩ := ht
  have h : x ∉ D := fun h => ne (K.owner ⟨h,hx.symm⟩ pa)
  obtain ⟨B,hB,hp⟩ := K.e.2 x h
  exact ⟨B,x,pa,⟨hB,hp.1⟩,hx⟩

theorem Env.start (K : Env G D) [Nonempty V] : Found G D := by
  have hd : D.Nonempty := by
    obtain ⟨p⟩ := ‹Nonempty V›
    by_cases hp : p ∈ D
    · exact ⟨p,hp⟩
    obtain ⟨i,hi,_⟩ := K.e.2 p hp
    exact ⟨i,hi⟩
  obtain ⟨A,hA⟩ := hd
  obtain ⟨a,b,_,ha,hb,_,ab,_,_⟩ := K.h.deg A
  obtain ⟨B,x,e⟩ := K.extendEdge ⟨hA,ha⟩
  obtain ⟨C,y,f⟩ := K.extendEdge ⟨hA,hb⟩
  by_cases h : ∃ u v, Edge G D B C u v
  · obtain ⟨u,v,g⟩ := h
    obtain ⟨z,pz,xz,uz⟩ := K.third e.q.mem x u
    obtain ⟨w,pw,yw,vw⟩ := K.third f.q.mem y v
    by_cases hx : x = u
    · subst u
      exact toFound e f ab pz pw xz yw (K.known e f ab pz pw xz yw g
        (.inr vw.symm) (.inl uz.symm) (.inl uz) (.inl (.inr ⟨a,by simp,e.adj.symm⟩)))
    by_cases hy : y = v
    · subst v
      exact toFound e f ab pz pw xz yw (K.known e f ab pz pw xz yw g
        (.inr vw.symm) (.inl uz.symm) (.inl uz) (.inr (.inr ⟨b,by simp,f.adj.symm⟩)))
    exact ⟨A,B,C,a,b,x,u,y,v,e,f,g,ab,hx,hy⟩
  obtain ⟨z,pz,xz,_⟩ := K.third e.q.mem x x
  obtain ⟨w,pw,yw,_⟩ := K.third f.q.mem y y
  have no : ∀ i j, G.Adj B i → G.Adj C j → ¬ G.Adj i j :=
    fun i j hi hj he => h ⟨i,j,⟨e.q.mem,hi⟩,⟨f.q.mem,hj⟩,he⟩
  exact toFound e f ab pz pw xz yw (K.exchange e f ab pz pw xz yw
    (no x w e.q.adj pw.adj) (fun h => no z y pz.adj f.q.adj h.symm)
    (apart (K.one pz (by simp)) (K.one pw (by simp)) no))

end
end G7.Block
