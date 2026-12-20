import GBlockLast
import GShort

namespace G7.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

theorem Env.endgame (K : Env G D) (r : Tri G D A B C a b x z y t)
    (h : Triple G D B x z s) (p : Triple G D C y t w) : False := by
  obtain ⟨J,u,v,l,q,bu,zv,wl⟩ := K.mate r p.r p.pr p.qr
  have aj := Edge.mk r.f.p q.p bu
  have bj := Edge.mk r.g.p q.q zv
  have cj := Edge.mk p.r q.r wl
  have R : Tri G D A B J a b x z u v := ⟨r.e,aj,bj,r.ab,r.xz,q.pq⟩
  obtain ⟨E,i,j,k,e,ai,vj,sk,g⟩ := K.outer r h p q bu zv wl
  obtain ⟨F,m,n,o,f,am,tn,so,d⟩ := K.outer R h q p r.f.adj r.g.adj wl.symm
  have ae := Edge.mk r.e.p e.p ai
  have af := Edge.mk r.e.p f.p am
  have cf := Edge.mk p.q f.q tn
  have je := Edge.mk q.q e.q vj
  have ef : E ≠ F := by
    rcases g with gy|gw
    · exact K.fork ⟨p.p,e.r,gy⟩ cf p.pq
    · exact K.fork ⟨p.r,e.r,gw⟩ cf p.qr.symm
  rcases g with gy|gw <;> rcases d with du|dl
  · exact K.no6 sk gy.symm r.f.adj.symm bu du so.symm
      (K.diff h.r p.p (K.sep r.g)) (K.diff e.r r.f.p (K.sep ae.rev))
      (K.diff p.p q.p (K.sep cj)) (K.diff r.f.p f.r (K.sep af))
      (K.diff q.p h.r (K.sep bj.rev)) (K.diff f.r e.r ef.symm)
  · exact K.finalSave R h q p r.f.adj r.g.adj wl.symm f e am tn so dl ai vj sk gy
  · exact K.finalSave r h p q bu zv wl e f ai vj sk gw am tn so du
  · exact K.no5 sk gw.symm wl dl so.symm
      (K.diff h.r p.r (K.sep r.g)) (K.diff e.r q.r (K.sep je.rev))
      (K.diff p.r f.r (K.sep cf)) (K.diff q.r h.r (K.sep bj.rev))
      (K.diff f.r e.r ef.symm)

theorem Env.impossible (K : Env G D) [Nonempty V] : False := by
  obtain ⟨A,B,C,a,b,x,z,y,t,r⟩ := K.start
  obtain ⟨w,pw,yw,tw⟩ := K.third r.f.q.mem y t
  obtain ⟨J,u,v,l,q,bu,zv,_⟩ := K.mate r pw yw tw
  have R : Tri G D A J B b a u v x z :=
    ⟨⟨r.f.p,q.p,bu⟩,r.e,⟨q.q,r.g.p,zv.symm⟩,r.ab.symm,q.pq,r.xz⟩
  obtain ⟨s,ps,xs,zs⟩ := K.third r.e.q.mem x z
  obtain ⟨E,i,j,k,e,ai,vj,_⟩ := K.mate R ps xs zs
  exact K.endgame ⟨⟨r.e.p,e.p,ai⟩,R.e,⟨e.q,q.q,vj.symm⟩,r.ab,e.pq,q.pq⟩ e q

end
end G7.Block

namespace G7

theorem no_eff {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {D : Finset V}
    (H : Hyp G) (he : Eff G D) : False :=
  Block.Env.impossible ⟨H,he,H.girth.no3,H.girth.no4,H.girth.no5,H.girth.no6⟩

end G7
