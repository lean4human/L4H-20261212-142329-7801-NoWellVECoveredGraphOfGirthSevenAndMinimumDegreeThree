import GPartner
import GExclude

namespace G7
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h t d u p q x y z : V} {i j : Fin 7}


theorem Both.impossible (B : Both G c K h t p q) (C : Clean G c K) (H : Hyp G) :
    False := by
  obtain ⟨d,u,a,b,D,ut⟩ := B.partner C H
  let r := fun i => c (turn 3 true i)
  have B' : Both G r K h t q p :=
    ⟨B.toSole.shift 3 true, (exclusive_shift 3 true).mpr B.right,
      (exclusive_shift 3 true).mpr B.left⟩
  obtain ⟨f,v,l,m,F,vt⟩ := B'.partner (C.shift H 3 true) H
  have s : Sole G c K f v := ⟨F.mem,(inner_shift 3 true).mp F.inner,
    fun x hx => F.unique x ((inner_shift 3 true).mpr hx)⟩
  have hl : Exclusive G c K f 1 l := (exclusive_shift 3 true).mp F.left
  have hm : Exclusive G c K f 5 m := (exclusive_shift 3 true).mp F.right
  exact fiveImpossible H C (B.toSole.double C H B.left B.right) D
    (s.double C H hl hm) ut vt.symm

theorem no_solo (H : Hyp G) : NoSolo G := by
  intro c K h t i p C s hp
  obtain ⟨j,x,hx,hf⟩ := s.another H C hp
  obtain ⟨b,hb⟩ : ∃ b, turn i b 3 = j :=
    (show ∀ m n : Fin 7, Far m n → ∃ b, turn m b 3 = n by unfold Far turn; decide) i j hf
  have B : Both G (fun l => c (turn i b l)) K h t p x := by
    refine ⟨s.shift i b,?_,?_⟩
    · rw [exclusive_shift,turn_zero]
      exact hp
    rw [exclusive_shift,hb]
    exact hx
  exact B.impossible (C.shift H i b) H

end
end G7
