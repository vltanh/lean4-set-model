module

public import SetModel.SetTheory.Supercompact

/-!
# Strongly compact cardinals

* `IsFineUltrafilter U κ X`: `U` is a fine `ω₁`-complete ultrafilter on `P_κ(X)`.
* `IsOmega1StronglyCompact κ`: the `ω₁`-strongly compact cardinals of Bagaria and Magidor.
* `IsStronglyCompact κ`.

## References

* J. Bagaria, M. Magidor, *On `ω₁`-strongly compact cardinals*, J. Symbolic Logic 79 (2014).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `U` is a fine `ω₁`-complete ultrafilter on `P_κ(X)`, the set of the subsets of `X` of size less
than `κ`. -/
structure IsFineUltrafilter (U κ X : V) : Prop where
  subset : ∀ A, A ∈ U → A ⊆ Pk κ X
  empty_notMem : ∅ ∉ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ Pk κ X → B ∈ U
  ultra : ∀ A, A ⊆ Pk κ X → A ∈ U ∨ Pk κ X \ A ∈ U
  complete : ∀ f, IsFunc f omega U → sep (Pk κ X) (fun s => ∀ k, k ∈ (omega : V) → s ∈ app f k) ∈ U
  fine : ∀ x, x ∈ X → sep (Pk κ X) (fun s => x ∈ s) ∈ U

/-- The cardinal `κ` is **`ω₁`-strongly compact**: for
every cardinal `l ≥ κ` there is a fine `ω₁`-complete ultrafilter on `P_κ(l)`. -/
def IsOmega1StronglyCompact (κ : V) : Prop :=
  IsCard κ ∧ ∀ l, IsCard l → κ ⊆ l → ∃ U, IsFineUltrafilter U κ l

/-- The cardinal `κ` is **strongly compact**: it is uncountable, and for every cardinal `l ≥ κ`
there is a fine `κ`-complete ultrafilter on `P_κ(l)`. -/
def IsStronglyCompact (κ : V) : Prop :=
  IsCard κ ∧ omega ∈ κ ∧ ∀ l, IsCard l → κ ⊆ l → ∃ U, IsFineUltrafilter U κ l ∧
    ∀ α f, α ∈ κ → IsFunc f α U → sep (Pk κ l) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ∈ U

variable {f₁ f₂ f₃ : (Fin n → V) → V}

theorem isFineUltrafilter_iff {U κ X : V} : IsFineUltrafilter U κ X ↔
    (∀ A, A ∈ U → A ⊆ Pk κ X) ∧ ∅ ∉ U ∧
    (∀ A, ∀ B, A ∈ U → A ⊆ B → B ⊆ Pk κ X → B ∈ U) ∧
    (∀ A, A ⊆ Pk κ X → A ∈ U ∨ Pk κ X \ A ∈ U) ∧
    (∀ f, IsFunc f omega U →
      sep (Pk κ X) (fun s => ∀ k, k ∈ (omega : V) → s ∈ app f k) ∈ U) ∧
    ∀ x, x ∈ X → sep (Pk κ X) (fun s => x ∈ s) ∈ U :=
  ⟨fun h => ⟨h.subset, h.empty_notMem, h.mono, h.ultra, h.complete, h.fine⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

@[defn] protected theorem DP.isFineUltrafilter (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => IsFineUltrafilter (f₁ c) (f₂ c) (f₃ c) := by
  simp only [isFineUltrafilter_iff]; prove_def

end SetModel
