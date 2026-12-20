import GQuietBase

namespace G7
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h t d u p q x y z : V} {i j : Fin 7}


omit [Fintype V] in
theorem four_ring (p q h : V) (K : Finset V) (i : Fin 7)
    (hp : Rim G c 0 p) (hq : Rim G c 3 q) (C : Ring7 G c)
    (nh : ¬ Hit G (four c K h p q) (c i)) : i=4 := by
  have ha : (i=4 ∨ i=0 ∨ i=3 ∨ i=1 ∨ i=6 ∨ Link i 1 ∨ Link i 6) :=
    (show ∀ j : Fin 7, j=4 ∨ j=0 ∨ j=3 ∨ j=1 ∨ j=6 ∨ Link j 1 ∨ Link j 6 by
        unfold Link
        decide) i
  have m1 : c 1 ∈ four c K h p q := four_mem.mpr (by simp)
  have m6 : c 6 ∈ four c K h p q := four_mem.mpr (by simp)
  rcases ha with e | e | e | e | e | e | e
  · exact e
  · subst i
    exact (nh (.inr ⟨_,four_mem.mpr (.inl rfl),hp.2⟩)).elim
  · subst i
    exact (nh (.inr ⟨_,four_mem.mpr (.inr (.inl rfl)),hq.2⟩)).elim
  · subst i
    exact (nh (.inl m1)).elim
  · subst i
    exact (nh (.inl m6)).elim
  · exact (nh (.inr ⟨_,m1,(C.edge _ _).mpr e⟩)).elim
  exact (nh (.inr ⟨_,m6,(C.edge _ _).mpr e⟩)).elim

namespace Both
variable (B : Both G c K h t p q) (C : Clean G c K) (H : Hyp G)
include B C H

theorem loss (n : ¬ Hit G (four c K h p q) x) :
    x=c 4 ∨ x=t ∨ Outside G c x ∧ ¬ Hit G K x := by
  by_cases ho : Off c x
  · by_cases he : Hit G K x
    · have hp : Priv G K h x :=
        lostPriv (fun a m => four_mem.mpr (.inr (.inr (.inr (.inr (mem_erase.mp m))))))
          (.inr ⟨_,four_mem.mpr (.inl rfl),B.left.2.1⟩) he n
      rcases B.toSole.priv_cases H C B.left B.right (by decide) hp with e | e | e
      · exact .inr (.inl e)
      · exact (n (.inl (four_mem.mpr (.inl e)))).elim
      exact (n (.inl (four_mem.mpr (.inr (.inl e))))).elim
    exact .inr (.inr ⟨C.boundary_hit he ho,he⟩)
  unfold Off at ho
  push Not at ho
  obtain ⟨j,rfl⟩ := ho
  exact .inl (congrArg c (four_ring p q h K j B.left.1 B.right.1 C.toRing7 n))

theorem ve : VE G (four c K h p q) := by
  intro a b ab
  by_contra! nn
  rcases B.loss C H nn.1 with rfl | rfl | ⟨ao,an⟩ <;>
    rcases B.loss C H nn.2 with rfl | rfl | ⟨bo,bn⟩
  · exact ab.ne rfl
  · exact B.inner.1.2 4 ab
  · exact bo.2 4 ab
  · exact B.inner.1.2 4 ab.symm
  · exact ab.ne rfl
  · exact B.toSole.quiet H C bo bn ab
  · exact ao.2 4 ab.symm
  · exact B.toSole.quiet H C ao an ab.symm
  exact (C.best.ve ab).elim (C.ext_unhit an ao.1) (C.ext_unhit bn bo.1)

end Both
end
end G7
