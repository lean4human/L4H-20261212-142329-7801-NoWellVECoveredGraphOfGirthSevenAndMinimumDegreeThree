import GBlock
import GMulti
import GExclude
import GMin

namespace G7

private theorem ve_exact {V : Type} {G : SimpleGraph V} (D : Finset V) :
    VE G D ↔ ∀ u v, G.Adj u v →
      ∃ d ∈ D, (d = u ∨ G.Adj u d) ∨ (d = v ∨ G.Adj v d) := by
  constructor
  · intro hv u v hu
    rcases hv hu with (hm | ⟨d,hd,ha⟩) | (hm | ⟨d,hd,ha⟩)
    · exact ⟨u,hm,.inl (.inl rfl)⟩
    · exact ⟨d,hd,.inl (.inr ha)⟩
    · exact ⟨v,hm,.inr (.inl rfl)⟩
    · exact ⟨d,hd,.inr (.inr ha)⟩
  · intro hv u v hu
    obtain ⟨d,hd,(rfl | ha) | (rfl | ha)⟩ := hv u v hu
    · exact .inl (.inl hd)
    · exact .inl (.inr ⟨_,hd,ha⟩)
    · exact .inr (.inl hd)
    · exact .inr (.inr ⟨_,hd,ha⟩)

theorem close_target (h : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Hyp G → NoSolo G) :
(
∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  let veDominating (D : Finset (Fin n)) : Prop :=
    ∀ u v : Fin n, G.Adj u v →
      ∃ d ∈ D, (d = u ∨ G.Adj u d) ∨ (d = v ∨ G.Adj v d)
  let minimalIndependentVE (D : Finset (Fin n)) : Prop :=
    G.IsIndepSet (D : Set (Fin n)) ∧ veDominating D ∧
      ∀ E : Finset (Fin n), E ⊆ D → veDominating E → E = D
  let wellVECovered : Prop :=
    ∀ D E : Finset (Fin n), minimalIndependentVE D → minimalIndependentVE E → D.card = E.card
  let minimumDegreeAtLeastThree : Prop :=
    ∀ v : Fin n, ∃ x y z : Fin n,
      G.Adj v x ∧ G.Adj v y ∧ G.Adj v z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z
  let hasCycleOfLength (k : ℕ) : Prop :=
    ∃ v : Fin n, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = k
  ¬ (G.Connected ∧ wellVECovered ∧ minimumDegreeAtLeastThree ∧
    hasCycleOfLength 7 ∧ ∀ k : ℕ, k < 7 → ¬ hasCycleOfLength k)

) := by
  intro n G veDominating minimalIndependentVE wellVECovered minimumDegreeAtLeastThree hasCycleOfLength
  rintro ⟨_,hw,hd,⟨v,_⟩,hg⟩
  let : Nonempty (Fin n) := ⟨v⟩
  have convert_min (D : Finset (Fin n)) (m : MinimalVE G D) : minimalIndependentVE D := by
    refine ⟨?_,(ve_exact D).mp m.1.ve,fun E he hv => m.2 E he ((ve_exact E).mpr hv)⟩
    intro x hx y hy _
    exact m.1.ind hx hy
  have H : Hyp G := make_hyp hg hd fun D E m k =>
    hw D E (convert_min D m) (convert_min E k)
  obtain ⟨D,he⟩ := eff_of_no_exclusive H (fun C hh hp => no_exclusive H (h _ _ H) C hh hp)
  exact no_eff H he

end G7
