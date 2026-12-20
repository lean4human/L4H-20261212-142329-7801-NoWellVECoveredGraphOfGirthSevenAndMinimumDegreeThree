import GRingGeom
import GTriple

namespace G7
open Finset
open scoped Classical
noncomputable section

variable {V : Type}

structure DoubleContact (G : SimpleGraph V) (c : Fin 7 → V) (K : Finset V)
    (d t : V) (i j : Fin 7) (a b : V) : Prop where
  mem : d ∈ K
  inner : InnerPriv G c K d t
  unique : ∀ x, InnerPriv G c K d x → x = t
  left : Exclusive G c K d i a
  right : Exclusive G c K d j b
  leftQuiet : ∀ z, Outside G c z → ¬ Hit G K z → ¬ G.Adj a z
  rightQuiet : ∀ z, Outside G c z → ¬ Hit G K z → ¬ G.Adj b z

private theorem labels3 : ∀ i j k : Fin 7, i ≠ j → Far i j →
    (i = k ∨ Far i k) → (j = k ∨ Far j k) → i = k ∨ j = k := by
  unfold Far
  decide

variable [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
    {d t a b x : V} {i j : Fin 7}

namespace DoubleContact

theorem casesPriv (P : DoubleContact G c K d t i j a b) (H : Hyp G) (C : Clean G c K)
    (ij : i ≠ j) (hx : Priv G K d x) : x = t ∨ x = a ∨ x = b := by
  have out := C.ext P.mem
  have off : Off c x := fun l e => out.2 l (e ▸ hx.1.symm)
  by_cases no : ∀ l, ¬ G.Adj (c l) x
  · exact .inl (P.unique x ⟨⟨off, no⟩, hx⟩)
  push Not at no
  obtain ⟨l, lx⟩ := no
  have rim : Rim G c l x := ⟨off,lx⟩
  have far := (C.contact_far H out P.left.1 P.right.1 P.left.2.1 P.right.2.1).resolve_left ij
  have il := C.contact_far H out P.left.1 rim P.left.2.1 hx.1
  have jl := C.contact_far H out P.right.1 rim P.right.2.1 hx.1
  right
  rcases labels3 i j l ij far il jl with rfl | rfl
  · exact .inl (C.contact_unique H out rim P.left.1 hx.1 P.left.2.1)
  exact .inr (C.contact_unique H out rim P.right.1 hx.1 P.right.2.1)

theorem quiet (P : DoubleContact G c K d t 2 5 a b) (H : Hyp G) (C : Clean G c K) :
    ∀ z, Outside G c z → ¬ Hit G K z → ¬ G.Adj t z := by
  have dp : Priv G (pair c K 0) d t := by
    refine ⟨P.inner.2.1, ?_⟩
    intro y ym yt
    rcases pair_zero.mp ym with rfl | rfl | m
    · exact (P.inner.1.2 2 yt).elim
    · exact (P.inner.1.2 5 yt).elim
    exact P.inner.2.2 m yt
  have only : ∀ y, Priv G (pair c K 0) d y → y = t := by
    intro y yp
    have pr : Priv G K d y := ⟨yp.1, fun _ hm hm' => yp.2 (C.sub hm) hm'⟩
    rcases P.casesPriv H C (by decide) pr with e | e | e
    · exact e
    · exact ((C.ext P.mem).1 2 (yp.2 (pair_zero.mpr (.inl rfl)) (e.symm ▸ P.left.1.2)).symm).elim
    exact ((C.ext P.mem).1 5 (yp.2 (pair_zero.mpr (.inr (.inl rfl)))
      (e.symm ▸ P.right.1.2)).symm).elim
  intro z oz nz tz
  exact (singleSwap H C.best (C.sub P.mem) dp only).2.2
    ⟨z,tz,fun zh => nz ((C.off_hit 0 oz.1).mp zh)⟩

end DoubleContact

def remThree (K : Finset V) (e d f : V) := ((K.erase e).erase d).erase f

def fiveSet (c : Fin 7 → V) (K : Finset V) (e d f d5 tf : V) :=
  insert (c 0) (insert (c 3) (insert d5 (insert tf (remThree K e d f))))

variable {e f te td tf e0 e3 d2 d5 f1 f5 : V}

omit [Fintype V] in
theorem remThree_mem : x ∈ remThree K e d f ↔ x ≠ f ∧ x ≠ d ∧ x ≠ e ∧ x ∈ K := by
  simp [remThree]

omit [Fintype V] in
theorem fiveSet_mem : x ∈ fiveSet c K e d f d5 tf ↔
    x = c 0 ∨ x = c 3 ∨ x = d5 ∨ x = tf ∨ x ∈ remThree K e d f := by
  simp [fiveSet]

structure FiveData (G : SimpleGraph V) (c : Fin 7 → V) (K : Finset V)
    (e d f te td tf e0 e3 d2 d5 f1 f5 : V) : Prop where
  clean : Clean G c K
  mid : DoubleContact G c K e te 0 3 e0 e3
  lhs : DoubleContact G c K d td 2 5 d2 d5
  rhs : DoubleContact G c K f tf 1 5 f1 f5
  de : G.Adj td te
  ef : G.Adj te tf

end
end G7
