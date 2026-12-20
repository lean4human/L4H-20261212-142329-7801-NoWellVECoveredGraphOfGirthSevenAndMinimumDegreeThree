import GBase

namespace G7
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {c : Fin 7 → V} {K : Finset V}

def Link (i j : Fin 7) : Prop := i+1=j ∨ j+1=i

def Far (i j : Fin 7) : Prop := i+3=j ∨ j+3=i

structure Ring7 (G : SimpleGraph V) (c : Fin 7 → V) : Prop where
  inj : Function.Injective c
  edge : ∀ i j, G.Adj (c i) (c j) ↔ Link i j

def Off (c : Fin 7 → V) (x : V) : Prop := ∀ i, x ≠ c i

def Rim (G : SimpleGraph V) (c : Fin 7 → V) (i : Fin 7) (x : V) : Prop :=
  Off c x ∧ G.Adj (c i) x

def pair (c : Fin 7 → V) (K : Finset V) (i : Fin 7) :=
  insert (c (i+2)) (insert (c (i+5)) K)

def Outside (G : SimpleGraph V) (c : Fin 7 → V) (x : V) : Prop :=
  Off c x ∧ ∀ i, ¬ G.Adj (c i) x

def InnerPriv (G : SimpleGraph V) (c : Fin 7 → V) (K : Finset V) (h x : V) : Prop :=
  Outside G c x ∧ Priv G K h x

def Exclusive (G : SimpleGraph V) (c : Fin 7 → V) (K : Finset V)
    (h : V) (i : Fin 7) (x : V) : Prop :=
  Rim G c i x ∧ Priv G K h x

structure Clean [Fintype V] (G : SimpleGraph V) (c : Fin 7 → V) (K : Finset V)
    : Prop extends Ring7 G c where
  ext : ∀ ⦃h⦄, h ∈ K → Outside G c h
  support : ∀ ⦃i x⦄, Rim G c i x → ∃ h ∈ K, G.Adj h x
  best : Best G (pair c K 0)

theorem pair_mem {x : V} {i : Fin 7} :
    x ∈ pair c K i ↔ x = c (i+2) ∨ x = c (i+5) ∨ x ∈ K := by
  simp only [pair, mem_insert]

theorem pair_zero {x : V} :
    x ∈ pair c K 0 ↔ x = c 2 ∨ x = c 5 ∨ x ∈ K := pair_mem

theorem Clean.disjoint [Fintype V] (C : Clean G c K) (i : Fin 7) : c i ∉ K :=
  fun h => (C.ext h).1 i rfl

theorem Clean.rim_off [Fintype V] (C : Clean G c K)
    {i : Fin 7} {x : V} (hx : Rim G c i x) : x ∉ K :=
  fun h => (C.ext h).2 i hx.2

end
end G7
