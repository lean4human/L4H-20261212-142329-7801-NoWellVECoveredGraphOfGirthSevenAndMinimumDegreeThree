import GForceRing

namespace G7
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Finset V} {h p q z : V}

theorem forceCleanTwo (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (pz : G.Adj p z) (hz : ¬ Hit G D z)
    (he : ∀ x, Priv G D h x → x = p ∨ x = q) :
    ∃ c K, Clean G c K ∧ c 0 = z ∧ pair c K 0 = D ∧ c 2 = h ∧ c 1 = p ∧ c 3 = q := by
  obtain ⟨aq, nb⟩ := twoInactive H B hh hp hq ne he ⟨z, pz, hz⟩
  have ha : ∀ x, Priv G D h x → Active G D x → x = p := by
    intro x hx ax
    exact (he x hx).resolve_right fun e => aq (e ▸ ax)
  obtain ⟨d, hd, dh, u, t, hu, ht, ut, de, qu, zt, _⟩ :=
    twoPoint H B hh hp hq ne pz hz ha nb
  obtain ⟨c, K, C, cz, eq, ch, cp, cq, _⟩ :=
    cleanTwoCenters H B hh hp hq ne pz hz he hd dh hu ht ut de qu zt
  exact ⟨c, K, C, cz, eq, ch, cp, cq⟩

theorem forceCleanMore (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (pz : G.Adj p z) (hz : ¬ Hit G D z)
    (ha : ∀ x, Priv G D h x → Active G D x → x = p) (nb : ¬ Blocked G D h q)
    (more : ¬ ∀ x, Priv G D h x → x = p ∨ x = q) :
    ∃ c K, Clean G c K ∧ c 0 = z ∧ pair c K 0 = D ∧ h ∈ K ∧ Exclusive G c K h 0 p := by
  obtain ⟨d, hd, dh, u, t, hu, ht, ut, de, _, zt, au, bu, _⟩ :=
    twoPoint H B hh hp hq ne pz hz ha nb
  have da : ∀ x, Priv G D d x → Active G D x → x = t := by
    intro x hx ax
    exact (de x hx).resolve_right fun e => au (e ▸ ax)
  obtain ⟨f, hf, fd, a, b, af, bf, ab, fe, ua, zb, _⟩ :=
    twoPoint H B hd ht hu ut.symm zt.symm hz da bu
  have fh : f ≠ h := by
    intro e
    subst f
    apply more
    intro x hx
    have xp := fe p hp
    have xq := fe q hq
    have xx := fe x hx
    grind
  obtain ⟨c, K, C, cz, eq, cd, _, _, cf, _⟩ :=
    cleanTwoCenters H B hd ht hu ut.symm zt.symm hz de hf fd af bf ab fe ua zb
  have hk : h ∈ K := by
    have hm : h ∈ pair c K 0 := eq.symm ▸ hh
    rw [pair_zero, cd, cf] at hm
    exact (hm.resolve_left dh.symm).resolve_left fh.symm
  refine ⟨c, K, C, cz, eq, hk, ⟨?_, ?_⟩, hp.1, ?_⟩
  · intro i e
    exact (C.ext hk).2 i (e ▸ hp.1.symm)
  · rw [cz]
    exact pz.symm
  intro y ym yp
  apply hp.2 _ yp
  rw [← eq, pair_zero]
  exact .inr (.inr ym)

theorem forceClean (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (pz : G.Adj p z) (hz : ¬ Hit G D z)
    (ha : ∀ x, Priv G D h x → Active G D x → x = p) (nb : ¬ Blocked G D h q) :
    ∃ c K, Clean G c K ∧ c 0 = z ∧ pair c K 0 = D := by
  by_cases he : ∀ x, Priv G D h x → x = p ∨ x = q
  · obtain ⟨c, K, C, cz, eq, _⟩ := forceCleanTwo H B hh hp hq ne pz hz he
    exact ⟨c,K,C,cz,eq⟩
  obtain ⟨c, K, C, cz, eq, _⟩ := forceCleanMore H B hh hp hq ne pz hz ha nb he
  exact ⟨c,K,C,cz,eq⟩

end
end G7
