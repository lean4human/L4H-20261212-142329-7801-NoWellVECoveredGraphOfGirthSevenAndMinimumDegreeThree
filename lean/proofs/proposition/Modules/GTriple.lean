import GTripleLoss

namespace G7
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
  {h d p q t u x y : V} {i : Fin 7}

namespace Obstruction
variable (O : Obstruction G c K h d p q t u)
include O

theorem classify (H : Hyp G) (hi : i=3 ∨ i=4)
    (hit : Hit G (pair c K 0) x)
    (nh : ¬ Hit G (triple K h d q (c 0) (c i)) x) :
    x ∈ pair c K 0 ∨ (Priv G (pair c K 0) h x ∧ ¬ Active G (pair c K 0) x) := by
  by_cases hx : Off c x
  · rcases O.leftover H hx hit nh with e | he
    · exact .inl (e.symm ▸ O.clean.sub O.dm)
    exact .inr he
  unfold Off at hx
  push Not at hx
  obtain ⟨j,rfl⟩ := hx
  apply Or.inl
  rw [pair_zero]
  rcases O.clean.triple_ring hi nh with e | e
  · exact .inl (congrArg c e)
  exact .inr (.inl (congrArg c e))

theorem noEdge (H : Hyp G) (hi : i=3 ∨ i=4)
    (hit : Hit G (pair c K 0) x)
    (nx : ¬ Hit G (triple K h d q (c 0) (c i)) x)
    (ny : ¬ Hit G (triple K h d q (c 0) (c i)) y)
    (xy : G.Adj x y) : False := by
  have nh : ¬ Hit G (triple K h d q (c 0) (c i)) h → False :=
    fun no => no (.inr ⟨q,mem_insert_self ..,O.hq.1⟩)
  rcases O.classify H hi hit nx with xm | ⟨xp,xa⟩
  · rcases O.classify H hi (.inr ⟨x,xm,xy.symm⟩) ny with ym | ⟨yp,_⟩
    · exact O.clean.best.ind xm ym xy
    exact nh ((yp.2 xm xy) ▸ nx)
  · have hy : Hit G (pair c K 0) y := by
      by_contra nn
      exact xa ⟨y,xy,nn⟩
    rcases O.classify H hi hy ny with ym | ⟨yp,_⟩
    · exact nh ((xp.2 ym xy.symm) ▸ ny)
    exact H.girth.no3 xp.1 xy yp.1.symm

theorem impossible (H : Hyp G) : False := by
  obtain ⟨j,hj,qn⟩ := O.clean.opp H q
  have hz : ¬ Hit G (pair c K 0) (c 0) := fun he => (O.clean.hit_ring 0 0).mp he rfl
  have hqz : ¬ G.Adj q (c 0) := fun e => O.qn (O.act q O.hq ⟨c 0,e,hz⟩).symm
  have hv : VE G (triple K h d q (c 0) (c j)) := by
    intro a b ab
    by_contra! nn
    rcases O.clean.best.ve ab with ha | hb
    · exact O.noEdge H hj ha nn.1 nn.2 ab
    exact O.noEdge H hj hb nn.2 nn.1 ab.symm
  exact (O.clean.triple_lt O.hm O.dm O.ne q _ _).not_ge
    (H.le O.clean.best.toMin ⟨O.clean.triple_ind O.hq hj qn hqz d,hv⟩)

end Obstruction
end G7
