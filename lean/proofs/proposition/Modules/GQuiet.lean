import GQuietKeep
import GQuietNew

namespace G7
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h t d u p q x y z : V} {i j : Fin 7}

theorem Both.quiet0 (B : Both G c K h t p q) (C : Clean G c K) (H : Hyp G)
    (hz : Outside G c z) (nh : ¬ Hit G K z) : ¬ G.Adj p z := by
  intro pz
  apply (B.larger C H).ne
  apply H.eq C.best.toMin
  refine ⟨⟨B.ind C H,B.ve C H⟩,fun x mx => ?_⟩
  by_cases e : x = h
  · exact B.fresh C H hz nh pz mx (.inl e)
  by_cases m : x ∈ K
  · exact B.keep C H m e
  exact B.fresh C H hz nh pz mx (.inr m)

theorem Sole.quiet_ex (s : Sole G c K h t) (C : Clean G c K) (H : Hyp G)
    (hp : Exclusive G c K h i p) (hz : Outside G c z) (nh : ¬ Hit G K z) :
    ¬ G.Adj p z := by
  obtain ⟨j,x,hx,hf⟩ := s.another H C hp
  obtain ⟨b,hb⟩ : ∃ b, turn i b 3 = j :=
    (show ∀ m n : Fin 7, Far m n → ∃ b, turn m b 3 = n by unfold Far turn; decide) i j hf
  have ht : Both G (fun l => c (turn i b l)) K h t p x := by
    refine ⟨s.shift i b,?_,?_⟩
    · rw [exclusive_shift,turn_zero]
      exact hp
    rw [exclusive_shift,hb]
    exact hx
  exact ht.quiet0 (C.shift H i b) H ((outside_shift i b).mpr hz) nh

theorem Sole.double (s : Sole G c K h t) (C : Clean G c K) (H : Hyp G)
    (hp : Exclusive G c K h i p) (hq : Exclusive G c K h j q) :
    DoubleContact G c K h t i j p q :=
  ⟨s.mem,s.inner,s.unique,hp,hq,fun _ => s.quiet_ex C H hp,fun _ => s.quiet_ex C H hq⟩

end
end G7
