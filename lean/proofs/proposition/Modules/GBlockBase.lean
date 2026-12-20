import GBase

namespace G7.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

structure Env (G : SimpleGraph V) (D : Finset V) : Prop where
  h : Hyp G
  e : Eff G D
  no3 : ∀ {a b c : V}, G.Adj a b → G.Adj b c → G.Adj c a → False
  no4 : ∀ {a b c d : V}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False
  no5 : ∀ {a b c d e : V}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a → a ≠ c → b ≠ d → c ≠ e → d ≠ a → e ≠ b → False
  no6 : ∀ {a b c d e f : V}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e f → G.Adj f a → a ≠ c → b ≠ d → c ≠ e → d ≠ f → e ≠ a → f ≠ b → False

structure Pt (G : SimpleGraph V) (D : Finset V) (A a : V) : Prop where
  mem : A ∈ D
  adj : G.Adj A a

structure Triple (G : SimpleGraph V) (D : Finset V) (A a b c : V) : Prop where
  p : Pt G D A a
  q : Pt G D A b
  r : Pt G D A c
  pq : a ≠ b
  pr : a ≠ c
  qr : b ≠ c
  all : ∀ i, G.Adj A i → i = a ∨ i = b ∨ i = c

structure Edge (G : SimpleGraph V) (D : Finset V) (A B a b : V) : Prop where
  p : Pt G D A a
  q : Pt G D B b
  adj : G.Adj a b

theorem Edge.rev (e : Edge G D A B a b) : Edge G D B A b a :=
  ⟨e.q,e.p,e.adj.symm⟩

theorem Env.out (K : Env G D) (p : Pt G D A a) : a ∉ D :=
  fun h => K.e.1.ind p.mem h p.adj

theorem Env.owner (K : Env G D) (p : Pt G D A a) (q : Pt G D B a) : A = B := by
  obtain ⟨_,_,h⟩ := K.e.2 a (K.out p)
  exact (h.2 p.mem p.adj).trans (h.2 q.mem q.adj).symm

theorem Env.diff (K : Env G D) (p : Pt G D A a) (q : Pt G D B b) (hne : A ≠ B) : a ≠ b :=
  fun h => hne (K.owner (h ▸ p) q)

theorem Env.nc (K : Env G D) (p : Pt G D A a) (h : B ∈ D) : a ≠ B :=
  fun he => K.out p (he.symm ▸ h)

theorem Env.same (K : Env G D) (p : Pt G D A a) (q : Pt G D A b) : ¬G.Adj a b :=
  fun h => K.no3 p.adj h q.adj.symm

theorem Env.sep (K : Env G D) (e : Edge G D A B a b) : A ≠ B :=
  fun h => K.same (h ▸ e.p) e.q e.adj

theorem Env.uniq (K : Env G D) (e : Edge G D A B a b)
    (f : Edge G D A B x y) : a = x ∧ b = y := by
  by_cases h : a = x
  · subst x
    refine ⟨rfl, Classical.byContradiction fun hby => ?_⟩
    exact K.no4 e.adj e.q.adj.symm f.q.adj f.adj.symm (K.nc e.p e.q.mem) hby
  by_cases hy : b = y
  · subst y
    exact (K.no4 e.adj f.adj.symm f.p.adj.symm e.p.adj h (K.nc e.q e.p.mem)).elim
  exact (K.no6 e.p.adj e.adj e.q.adj.symm f.q.adj f.adj.symm f.p.adj.symm
    (K.nc e.q e.p.mem).symm (K.nc e.p e.q.mem) hy (K.nc f.p f.q.mem).symm
    (K.nc f.q f.p.mem) (Ne.symm h)).elim

theorem Env.fork (K : Env G D) (e : Edge G D A B a b)
    (f : Edge G D A C x y) (hne : a ≠ x) : B ≠ C := by
  rintro rfl
  exact hne (K.uniq e f).1

theorem Env.third (K : Env G D) (h : A ∈ D) (a b : V) :
    ∃ c, Pt G D A c ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := K.h.deg A
  by_cases ax : a = x
  · subst a
    by_cases by' : b = y
    · exact ⟨z,⟨h,hz⟩,xz,by' ▸ yz⟩
    exact ⟨y,⟨h,hy⟩,xy,by'⟩
  by_cases bx : b = x
  · subst b
    by_cases ay : a = y
    · exact ⟨z,⟨h,hz⟩,ay ▸ yz,xz⟩
    exact ⟨y,⟨h,hy⟩,ay,xy⟩
  exact ⟨x,⟨h,hx⟩,ax,bx⟩

end
end G7.Block
