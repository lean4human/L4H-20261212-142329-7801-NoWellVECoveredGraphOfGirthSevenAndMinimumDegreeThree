import GClean
import GSwapExtra

namespace G7
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {c : Fin 7 → V}

theorem ringOfSteps (H : ShortFree G) (step : ∀ i, G.Adj (c i) (c (i+1)))
    (sep : ∀ i, c i ≠ c (i+1+1)) : Ring7 G c := by
  have tri : ∀ i, c i ≠ c (i+1+1+1) := by
    intro i e
    have last := step (i+1+1)
    rw [← e] at last
    exact H.no3 (step i) (step (i+1)) last
  have two : ∀ i, ¬ G.Adj (c i) (c (i+1+1)) :=
    fun i a => H.no3 (step i) (step (i+1)) a.symm
  have three : ∀ i, ¬ G.Adj (c i) (c (i+1+1+1)) :=
    fun i a => H.no4 (step i) (step (i+1)) (step (i+1+1)) a.symm (sep i) (sep (i+1))
  have cases7 : ∀ i j : Fin 7, i = j ∨ i+1 = j ∨ j+1 = i ∨ i+1+1 = j ∨ j+1+1 = i ∨
      i+1+1+1 = j ∨ j+1+1+1 = i := by decide
  constructor
  · intro i j eq
    rcases cases7 i j with e | e | e | e | e | e | e
    · exact e
    · exact ((step i).ne (e.symm ▸ eq)).elim
    · exact ((step j).ne (e.symm ▸ eq.symm)).elim
    · exact (sep i (e.symm ▸ eq)).elim
    · exact (sep j (e.symm ▸ eq.symm)).elim
    · exact (tri i (e.symm ▸ eq)).elim
    exact (tri j (e.symm ▸ eq.symm)).elim
  intro i j
  constructor
  · intro a
    rcases cases7 i j with e | e | e | e | e | e | e
    · exact (a.ne (congrArg c e)).elim
    · exact .inl e
    · exact .inr e
    · exact (two i (e.symm ▸ a)).elim
    · exact (two j (e.symm ▸ a.symm)).elim
    · exact (three i (e.symm ▸ a)).elim
    exact (three j (e.symm ▸ a.symm)).elim
  rintro (e | e)
  · exact e ▸ step i
  exact e ▸ (step j).symm

variable [Fintype V] {D : Finset V} {h p q z d u t : V}

theorem cleanTwoCenters (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (pz : G.Adj p z) (hz : ¬ Hit G D z)
    (he : ∀ x, Priv G D h x → x = p ∨ x = q) (hd : d ∈ D) (dh : d ≠ h)
    (hu : Priv G D d u) (ht : Priv G D d t) (ut : u ≠ t)
    (de : ∀ x, Priv G D d x → x = t ∨ x = u) (qu : G.Adj q u) (zt : G.Adj z t) :
    ∃ c K, Clean G c K ∧ c 0 = z ∧ pair c K 0 = D ∧ c 2 = h ∧ c 1 = p ∧ c 3 = q ∧
      c 5 = d ∧ c 6 = t ∧ c 4 = u := by
  let c : Fin 7 → V := ![z,p,h,q,u,d,t]
  let K := (D.erase h).erase d
  have pD := privOff B.ind hh hp
  have qD := privOff B.ind hh hq
  have uD := privOff B.ind hd hu
  have tD := privOff B.ind hd ht
  have zD : z ∉ D := fun m => hz (.inl m)
  have ring : Ring7 G c := by
    apply ringOfSteps H.girth
    · intro i
      fin_cases i
      · exact pz.symm
      · exact hp.1.symm
      · exact hq.1
      · exact qu
      · exact hu.1.symm
      · exact ht.1
      exact zt.symm
    intro i
    fin_cases i
    · exact show z ≠ h from fun e => zD (e.symm ▸ hh)
    · exact ne
    · exact show h ≠ u from fun e => uD (e ▸ hh)
    · exact show q ≠ d from fun e => qD (e.symm ▸ hd)
    · exact ut
    · exact show d ≠ z from fun e => zD (e ▸ hd)
    exact show t ≠ p from fun e => dh (hp.2 hd (e ▸ ht.1))
  have km : ∀ x, x ∈ K ↔ x ≠ d ∧ x ≠ h ∧ x ∈ D := by simp [K]
  have eq : pair c K 0 = D := by
    ext x
    rw [pair_zero, km]
    change x = h ∨ x = d ∨ x ≠ d ∧ x ≠ h ∧ x ∈ D ↔ x ∈ D
    grind
  have extK : ∀ ⦃x⦄, x ∈ K → Outside G c x := by
    intro x xm
    obtain ⟨xd, xh, dx⟩ := (km x).mp xm
    constructor
    · intro i
      fin_cases i
      · exact show x ≠ z from fun e => zD (e ▸ dx)
      · exact show x ≠ p from fun e => pD (e ▸ dx)
      · exact xh
      · exact show x ≠ q from fun e => qD (e ▸ dx)
      · exact show x ≠ u from fun e => uD (e ▸ dx)
      · exact xd
      exact show x ≠ t from fun e => tD (e ▸ dx)
    intro i a
    fin_cases i
    · exact hz (.inr ⟨x, dx, a⟩)
    · exact xh (hp.2 dx a.symm)
    · exact B.ind hh dx a
    · exact xh (hq.2 dx a.symm)
    · exact xd (hu.2 dx a.symm)
    · exact B.ind hd dx a
    exact xd (ht.2 dx a.symm)
  have coveredRim : ∀ i x, Rim G c i x → Hit G D x := by
    intro i x hx
    by_contra nx
    have a := hx.2
    fin_cases i
    · exact hz ((B.ve a).resolve_right nx)
    · exact hx.1 0 (twoUnique H B hh hp hq ne he pz hz x a nx)
    · exact nx (.inr ⟨h, hh, a.symm⟩)
    · exact (twoInactive H B hh hp hq ne he ⟨z,pz,hz⟩).1 ⟨x, a, nx⟩
    · exact (twoInactive H B hd ht hu ut.symm de ⟨z,zt.symm,hz⟩).1 ⟨x, a, nx⟩
    · exact nx (.inr ⟨d, hd, a.symm⟩)
    exact hx.1 0 (twoUnique H B hd ht hu ut.symm de zt.symm hz x a nx)
  refine ⟨c, K, ⟨ring, extK, ?_, eq.symm ▸ B⟩, rfl, eq, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro i x hx
  have xh : x ≠ h := hx.1 2
  have xd : x ≠ d := hx.1 5
  have both : G.Adj h x → G.Adj d x → False := fun hx' dx =>
    H.girth.no5 hq.1 qu hu.1.symm dx hx'.symm
      (ring.inj.ne (show (2 : Fin 7) ≠ 4 by decide))
      (ring.inj.ne (show (3 : Fin 7) ≠ 5 by decide))
      (hx.1 4).symm dh (hx.1 3)
  rcases coveredRim i x hx with xm | ⟨y, ym, xy⟩
  · exact ((extK ((km x).mpr ⟨xd, xh, xm⟩)).2 i hx.2).elim
  by_contra no
  have only : ∀ ⦃w⦄, w ∈ D → G.Adj w x → w = d ∨ w = h := by
    intro w wm wx
    by_contra! nw
    exact no ⟨w, (km w).mpr ⟨nw.1, nw.2, wm⟩, wx⟩
  rcases only ym xy.symm with yd | yh
  · subst y
    have pr : Priv G D d x :=
      ⟨xy.symm, fun _ wm wx => (only wm wx).resolve_right fun e => both (e ▸ wx) xy.symm⟩
    exact (de x pr).elim (hx.1 6) (hx.1 4)
  subst y
  have pr : Priv G D h x :=
    ⟨xy.symm, fun _ wm wx => (only wm wx).resolve_left fun e => both xy.symm (e ▸ wx)⟩
  exact (he x pr).elim (hx.1 1) (hx.1 3)

end
end G7
