import GFiveGeom

namespace G7
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}
    {e d f te td tf e0 e3 d2 d5 f1 f5 x y : V}

namespace FiveData

variable (P : FiveData G c K e d f te td tf e0 e3 d2 d5 f1 f5)
include P

private theorem onCycle (i : Fin 7) : Hit G (fiveSet c K e d f d5 tf) (c i) := by
  have m : c 0 ∈ (fiveSet c K e d f d5 tf) := fiveSet_mem.mpr (.inl rfl)
  have n : c 3 ∈ (fiveSet c K e d f d5 tf) := fiveSet_mem.mpr (.inr (.inl rfl))
  have d : d5 ∈ (fiveSet c K e d f d5 tf) := fiveSet_mem.mpr (.inr (.inr (.inl rfl)))
  fin_cases i
  · exact .inl m
  · exact .inr ⟨_,m,(P.clean.edge 1 0).mpr (.inr rfl)⟩
  · exact .inr ⟨_,n,(P.clean.edge 2 3).mpr (.inl rfl)⟩
  · exact .inl n
  · exact .inr ⟨_,n,(P.clean.edge 4 3).mpr (.inr rfl)⟩
  · exact .inr ⟨_,d,P.lhs.right.1.2⟩
  exact .inr ⟨_,m,(P.clean.edge 6 0).mpr (.inl rfl)⟩

private theorem edgeE (H : Hyp G) (ex : G.Adj e x) : Hit G (fiveSet c K e d f d5 tf) x := by
  by_contra no
  have pr : Priv G K e x := by
    refine ⟨ex, ?_⟩
    intro y ym yx
    by_contra ye
    have yd : y ≠ d := fun eq => P.noDE H (eq ▸ yx) ex
    have yf : y ≠ f := fun eq => P.noEF H ex (eq ▸ yx)
    exact no (.inr ⟨y,fiveSet_mem.mpr (.inr (.inr (.inr (.inr
      (remThree_mem.mpr ⟨yf,yd,ye,ym⟩))))), yx.symm⟩)
  apply no
  rcases P.mid.casesPriv H P.clean (by decide) pr with rfl | rfl | rfl
  · exact .inr ⟨_,fiveSet_mem.mpr (.inr (.inr (.inr (.inl rfl)))),P.ef⟩
  · exact .inr ⟨_,fiveSet_mem.mpr (.inl rfl),P.mid.left.1.2.symm⟩
  exact .inr ⟨_,fiveSet_mem.mpr (.inr (.inl rfl)),P.mid.right.1.2.symm⟩

private theorem missed (H : Hyp G) (nx : ¬ Hit G (fiveSet c K e d f d5 tf) x) (ny : ¬ Hit G (fiveSet c K e d f d5 tf) y)
    (xy : G.Adj x y) :
    (Outside G c x ∧ ¬ Hit G K x) ∨ x = td ∨ x = d2 ∨ x = f1 ∨ x = f5 := by
  have no : ∀ w ∈ K, G.Adj w x → w = d ∨ w = f := by
    intro w wm wx
    have we : w ≠ e := fun eq => nx (P.edgeE H (eq ▸ wx))
    by_contra! n
    exact nx (.inr ⟨w,fiveSet_mem.mpr (.inr (.inr (.inr (.inr
      (remThree_mem.mpr ⟨n.2,n.1,we,wm⟩))))),wx.symm⟩)
  by_cases hx : Hit G K x
  · right
    rcases hx with xm | ⟨w,wm,xw⟩
    · have xe : x ≠ e := fun eq => ny (P.edgeE H (eq ▸ xy))
      have xd : x ≠ d := by
        intro eq
        exact nx (.inr ⟨d5,fiveSet_mem.mpr (.inr (.inr (.inl rfl))),eq.symm ▸ P.lhs.right.2.1⟩)
      have xf : x ≠ f := by
        intro eq
        exact nx (.inr ⟨tf,fiveSet_mem.mpr (.inr (.inr (.inr (.inl rfl)))),
          eq.symm ▸ P.rhs.inner.2.1⟩)
      exact (nx (.inl (fiveSet_mem.mpr (.inr (.inr (.inr (.inr
        (remThree_mem.mpr ⟨xf,xd,xe,xm⟩)))))))).elim
    rcases no w wm xw.symm with wd | wf
    · subst w
      have pr : Priv G K d x := ⟨xw.symm,fun a am ax =>
        (no a am ax).resolve_right fun eq => P.noDF H xw.symm (eq ▸ ax)⟩
      rcases P.lhs.casesPriv H P.clean (by decide) pr with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      exact (nx (.inl (fiveSet_mem.mpr (.inr (.inr (.inl h)))))).elim
    subst w
    have pr : Priv G K f x := ⟨xw.symm,fun a am ax =>
      (no a am ax).resolve_left fun eq => P.noDF H (eq ▸ ax) xw.symm⟩
    rcases P.rhs.casesPriv H P.clean (by decide) pr with h | rest
    · exact (nx (.inl (fiveSet_mem.mpr (.inr (.inr (.inr (.inl h))))))).elim
    exact .inr (.inr rest)
  have off : Off c x := fun i eq => nx (eq.symm ▸ P.onCycle i)
  refine .inl ⟨⟨off,?_⟩,hx⟩
  intro i ix
  obtain ⟨w,wm,wx⟩ := P.clean.support (i := i) ⟨off,ix⟩
  exact hx (.inr ⟨w,wm,wx.symm⟩)

private theorem excluded (H : Hyp G) (nx : ¬ Hit G (fiveSet c K e d f d5 tf) x) (ny : ¬ Hit G (fiveSet c K e d f d5 tf) y)
    (xy : G.Adj x y) : x = td ∨ x = d2 ∨ x = f1 ∨ x = f5 := by
  rcases P.missed H nx ny xy with ⟨out,n⟩ | rest
  · rcases P.missed H ny nx xy.symm with ⟨out',n'⟩ | rfl | rfl | rfl | rfl
    · exact ((P.clean.best.ve xy).elim
        (fun h => n ((P.clean.off_hit 0 out.1).mp h))
        (fun h => n' ((P.clean.off_hit 0 out'.1).mp h))).elim
    · exact (P.lhs.quiet H P.clean _ out n xy.symm).elim
    · exact (P.lhs.leftQuiet _ out n xy.symm).elim
    · exact (P.rhs.leftQuiet _ out n xy.symm).elim
    exact (P.rhs.rightQuiet _ out n xy.symm).elim
  exact rest

private theorem atRim (H : Hyp G) (nx : ¬ Hit G (fiveSet c K e d f d5 tf) x) (ny : ¬ Hit G (fiveSet c K e d f d5 tf) y)
    (xy : G.Adj x y) : ∃ i, Rim G c i x := by
  rcases P.excluded H nx ny xy with rfl | rfl | rfl | rfl
  · rcases P.excluded H ny nx xy.symm with rfl | rfl | rfl | rfl
    · exact (xy.ne rfl).elim
    · exact (H.girth.no3 P.lhs.inner.2.1 xy P.lhs.left.2.1.symm).elim
    · exact (P.td_f H P.rhs.left xy).elim
    exact (P.td_f H P.rhs.right xy).elim
  · exact ⟨_,P.lhs.left.1⟩
  · exact ⟨_,P.rhs.left.1⟩
  exact ⟨_,P.rhs.right.1⟩

theorem dominating (H : Hyp G) : VE G (fiveSet c K e d f d5 tf) := by
  intro x y xy
  by_contra! n
  obtain ⟨_,rx⟩ := P.atRim H n.1 n.2 xy
  obtain ⟨_,ry⟩ := P.atRim H n.2 n.1 xy.symm
  exact P.clean.rim_ind H rx ry xy

end FiveData

theorem fiveImpossible (H : Hyp G) (C : Clean G c K)
    (E : DoubleContact G c K e te 0 3 e0 e3)
    (D : DoubleContact G c K d td 2 5 d2 d5)
    (F : DoubleContact G c K f tf 1 5 f1 f5)
    (de : G.Adj td te) (ef : G.Adj te tf) : False := by
  have P : FiveData G c K e d f te td tf e0 e3 d2 d5 f1 f5 := ⟨C,E,D,F,de,ef⟩
  exact (P.smaller H).not_ge (H.le C.best.toMin ⟨P.independent H, P.dominating H⟩)

end
end G7
