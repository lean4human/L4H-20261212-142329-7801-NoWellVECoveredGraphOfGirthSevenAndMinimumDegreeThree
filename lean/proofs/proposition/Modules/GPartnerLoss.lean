import GPartnerBase

namespace G7
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h t d u p q x y z : V} {i j : Fin 7}


namespace Both
variable (B : Both G c K h t p q) (C : Clean G c K) (H : Hyp G)
include B C H

theorem tri_fresh (hd : d ∈ triSet c K h t)
    (hn : ¬ ∃ x, Priv G (triSet c K h t) d x) : d ≠ h ∧ d ∈ K := by
  have hf {k i : Fin 7} (hi : Link k i)
      (hk : ∀ j, (j=0 ∨ j=2 ∨ j=5) → Link j i → j=k) :
      Priv G (triSet c K h t) (c k) (c i) := by
    refine ⟨(C.edge _ _).mpr hi,fun a ma ae => ?_⟩
    rcases (tri_mem (C.ext B.mem).1).mp ma with rfl | rfl | rfl | rfl | ⟨_,am⟩
    · exact congrArg c (hk 0 (.inl rfl) ((C.edge _ _).mp ae))
    · exact (B.inner.1.2 i ae.symm).elim
    · exact congrArg c (hk 2 (.inr (.inl rfl)) ((C.edge _ _).mp ae))
    · exact congrArg c (hk 5 (.inr (.inr rfl)) ((C.edge _ _).mp ae))
    exact ((C.ext am).2 i ae.symm).elim
  rcases (tri_mem (C.ext B.mem).1).mp hd with rfl | rfl | rfl | rfl | ans
  · apply False.elim
    apply hn
    refine ⟨p,B.left.1.2,fun a ma ae => ?_⟩
    rcases (tri_mem (C.ext B.mem).1).mp ma with rfl | rfl | rfl | rfl | ⟨ne,am⟩
    · rfl
    · exact (H.girth.no3 B.inner.2.1 ae B.left.2.1.symm).elim
    · exact (C.ext B.mem).1 2 ((C.priv_ex H B.mem B.left).2 (pair_zero.mpr (.inl rfl)) ae).symm |>.elim
    · exact (C.ext B.mem).1 5 ((C.priv_ex H B.mem B.left).2 (pair_zero.mpr (.inr (.inl rfl))) ae).symm |>.elim
    exact (ne (B.left.2.2 am ae)).elim
  · apply False.elim
    apply hn
    refine ⟨h,B.inner.2.1.symm,fun a ma ae => ?_⟩
    rcases (tri_mem (C.ext B.mem).1).mp ma with rfl | rfl | rfl | rfl | ⟨_,am⟩
    · exact ((C.ext B.mem).2 0 ae).elim
    · rfl
    · exact ((C.ext B.mem).2 2 ae).elim
    · exact ((C.ext B.mem).2 5 ae).elim
    exact (C.ind am B.mem ae).elim
  · exact (hn ⟨c 3,hf (.inl rfl) (by unfold Link; decide)⟩).elim
  · exact (hn ⟨c 4,hf (.inr rfl) (by unfold Link; decide)⟩).elim
  exact ans

theorem tri_lost :
    ∃ d ∈ K, d ≠ h ∧ ¬ ∃ x, Priv G (triSet c K h t) d x := by
  have hn : ¬ ∀ d ∈ triSet c K h t, ∃ x, Priv G (triSet c K h t) d x := by
    intro hm
    exact (B.tri_large C).ne (H.eq C.best.toMin ⟨B.tri_good C H,fun d => hm d⟩)
  push Not at hn
  obtain ⟨d,hd,he⟩ := hn
  have hm : ¬ ∃ x, Priv G (triSet c K h t) d x := fun ⟨x,hx⟩ => he x hx
  obtain ⟨ne,dm⟩ := B.tri_fresh C H hd hm
  exact ⟨d,dm,ne,hm⟩

end Both
end
end G7
