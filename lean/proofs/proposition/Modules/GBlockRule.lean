import GBlockGood

namespace G7.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

theorem Env.force3 (K : Env G D) (h : E ∈ D)
    (P Q R : V → Prop)
    (hp : ∀ i j, P i → P j → i = j)
    (hq : ∀ i j, Q i → Q j → i = j)
    (hr : ∀ i j, R i → R j → i = j)
    (cov : ∀ i, G.Adj E i → P i ∨ Q i ∨ R i) :
    ∃ i j k, Triple G D E i j k ∧ P i ∧ Q j ∧ R k := by
  have ex : ∀ (L M N : V → Prop), (∀ i j, M i → M j → i = j) →
      (∀ i j, N i → N j → i = j) →
      (∀ i, G.Adj E i → L i ∨ M i ∨ N i) → ∃ i, Pt G D E i ∧ L i := by
    intro L M N hm hn hl
    obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := K.h.deg E
    by_contra! hf
    have bin (a : V) (ha : G.Adj E a) := (hl a ha).resolve_left (hf a ⟨h,ha⟩)
    rcases bin i hi with mi|ni
    · have nj := (bin j hj).resolve_left (fun mj => ij (hm i j mi mj))
      exact (bin k hk).elim (fun mk => ik (hm i k mi mk)) (fun nk => jk (hn j k nj nk))
    · have mj := (bin j hj).resolve_right (fun nj => ij (hn i j ni nj))
      exact (bin k hk).elim (fun mk => jk (hm j k mj mk)) (fun nk => ik (hn i k ni nk))
  obtain ⟨i,hi,pi⟩ := ex P Q R hq hr cov
  obtain ⟨j,hj,qj⟩ := ex Q P R hp hr (by intro u hu; specialize cov u hu; tauto)
  obtain ⟨k,hk,rk⟩ := ex R P Q hp hq (by intro u hu; specialize cov u hu; tauto)
  have he (x : V) (hx : G.Adj E x) : x = i ∨ x = j ∨ x = k :=
    (cov x hx).imp (fun px => hp x i px pi)
      (Or.imp (fun qx => hq x j qx qj) (fun rx => hr x k rx rk))
  refine ⟨i,j,k,⟨hi,hj,hk,?_,?_,?_,he⟩,pi,qj,rk⟩
  · obtain ⟨u,hu,iu,ku⟩ := K.third h i k
    intro hij
    rcases he u hu.adj with e|e|e
    · exact iu e.symm
    · exact iu (hij.trans e.symm)
    · exact ku e.symm
  · obtain ⟨u,hu,iu,ju⟩ := K.third h i j
    intro hik
    rcases he u hu.adj with e|e|e
    · exact iu e.symm
    · exact ju e.symm
    · exact iu (hik.trans e.symm)
  · obtain ⟨u,hu,iu,ju⟩ := K.third h i j
    intro hjk
    rcases he u hu.adj with e|e|e
    · exact iu e.symm
    · exact ju e.symm
    · exact ju (hjk.trans e.symm)

theorem Env.retained (K : Env G D) {L T : Finset V} (P : Batch G D T L T)
    (lt : L.card < T.card) (priv : ∀ a ∈ T, ∃ b, Priv G (swap D L T) a b) :
    ∃ E ∈ D, ∀ i, G.Adj E i → ∃ t ∈ T, G.Adj t i := by
  by_contra! h
  have hm : Min G (swap D L T) := by
    refine ⟨K.good P (Subset.refl _) (fun _ h => Or.inl h),?_⟩
    intro E hE
    rcases mem_union.mp hE with he|he
    · obtain ⟨hd,_⟩ := mem_sdiff.mp he
      obtain ⟨i,hi,hf⟩ := h E hd
      refine ⟨i,hi,?_⟩
      intro t ht hti
      rcases mem_union.mp ht with th|th
      · exact K.owner ⟨(mem_sdiff.mp th).1,hti⟩ ⟨hd,hi⟩
      · exact (hf t th hti).elim
    · exact priv E he
  have hsize := K.size P P.sub
  have heq := K.h.eq K.e.1 hm
  omega

theorem Env.blocker (K : Env G D) (pa : Pt G D A a) (pb : Pt G D A b)
    (pz : Pt G D B z) (pw : Pt G D C w) (hE : E ∈ D)
    (h : ∀ i, G.Adj E i → ∃ t ∈ ({a,b,z,w} : Finset V), G.Adj t i) :
    ∃ α β γ, Triple G D E α β γ ∧ G.Adj z α ∧ G.Adj w β ∧ (G.Adj a γ ∨ G.Adj b γ) := by
  let R := fun i => ∃ t, Edge G D A E t i ∧ (t = a ∨ t = b)
  have he : ∀ i, G.Adj E i → Edge G D B E z i ∨ Edge G D C E w i ∨ R i := by
    intro i hi
    obtain ⟨t,ht,ha⟩ := h i hi
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inr ⟨_,⟨pa,⟨hE,hi⟩,ha⟩,Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨_,⟨pb,⟨hE,hi⟩,ha⟩,Or.inr rfl⟩)
    · exact Or.inl ⟨pz,⟨hE,hi⟩,ha⟩
    · exact Or.inr (Or.inl ⟨pw,⟨hE,hi⟩,ha⟩)
  have hr : ∀ i j, R i → R j → i = j := by
    rintro i j ⟨_,e,_⟩ ⟨_,f,_⟩
    exact (K.uniq e f).2
  obtain ⟨i,j,k,t,e,f,u,g,hg⟩ := K.force3 hE _ _ R
    (fun _ _ e f => (K.uniq e f).2) (fun _ _ e f => (K.uniq e f).2) hr he
  refine ⟨i,j,k,t,e.adj,f.adj,?_⟩
  rcases hg with rfl|rfl
  · exact Or.inl g.adj
  · exact Or.inr g.adj

end
end G7.Block
