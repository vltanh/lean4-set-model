module

public import SetModel.SetTheory.Club
public import SetModel.SetTheory.ConstructibleCodes
public import SetModel.SetTheory.UniformTerms
public import SetModel.Determinacy.InductiveSets
public import SetModel.Determinacy.PartitionCardinals

/-!
# Successor cardinals, closed unbounded sets and stationary sets

* `cardSucc x`: the least ordinal that does not inject into `x`; for an infinite cardinal `κ` this
  is `κ⁺`. `cardSuccOmega κ` is `κ^{+ω}`.
* `IsSing θ`: the cardinal `θ` is infinite and singular.
* `IsClubIn C δ`, `IsStationary S δ`: closed unbounded and stationary subsets of an ordinal `δ`.
* `cofOmega δ`: the limit ordinals below `δ` of cofinality `ω`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The least ordinal that does not inject into `x`. For an infinite cardinal `κ` this is the
successor cardinal `κ⁺`. -/
noncomputable def cardSucc (x : V) : V := lst fun μ => ¬ μ ≼ᶜ x

@[defn] protected theorem DT.cardSucc {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => cardSucc (f c) := by unfold SetModel.cardSucc; prove_def

/-- The cardinal `κ^{+ω}`: the supremum of `κ`, `κ⁺`, `κ⁺⁺`, …. -/
noncomputable def cardSuccOmega (x : V) : V := bigU omega (natRec x fun _ y => cardSucc y)

@[defn] protected theorem DT.cardSuccOmega {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => cardSuccOmega (f c) := by unfold SetModel.cardSuccOmega; prove_def

/-- `θ` is a singular cardinal. -/
def IsSing (θ : V) : Prop := IsCard θ ∧ omega ⊆ θ ∧ ¬ IsReg θ

@[defn] protected theorem DP.isSing {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsSing (f c) := by unfold IsSing; prove_def

/-- `C` is a closed unbounded subset of the ordinal `δ`: it contains every nonzero `α < δ` in which
it is unbounded. -/
def IsClubIn (C δ : V) : Prop :=
  C ⊆ δ ∧ (∀ α, α ∈ δ → ∃ β, β ∈ C ∧ α ∈ β) ∧
    ∀ α, α ∈ δ → ∅ ∈ α → (∀ β, β ∈ α → ∃ η, η ∈ C ∧ η ∈ α ∧ β ∈ η) → α ∈ C

@[defn] protected theorem DP.isClubIn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsClubIn (f c) (g c) := by unfold IsClubIn; prove_def

/-- `S` is stationary in `δ`: it meets every closed unbounded subset of `δ`. -/
def IsStationary (S δ : V) : Prop := ∀ C, IsClubIn C δ → ∃ α, α ∈ S ∧ α ∈ C

@[defn] protected theorem DP.isStationary {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsStationary (f c) (g c) := by unfold IsStationary; prove_def

/-- The set of the limit ordinals below `δ` that have a countable cofinal subset. -/
noncomputable def cofOmega (δ : V) : V :=
  sep δ fun α => ∅ ∈ α ∧ ∃ a, a ≼ᶜ omega ∧ a ⊆ α ∧ ∀ β, β ∈ α → ∃ η, η ∈ a ∧ β ∈ η

@[defn] protected theorem DT.cofOmega {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => cofOmega (f c) := by unfold SetModel.cofOmega; prove_def

theorem mem_cofOmega {δ α : V} : α ∈ cofOmega δ ↔ α ∈ δ ∧ ∅ ∈ α ∧
    ∃ a, a ≼ᶜ omega ∧ a ⊆ α ∧ ∀ β, β ∈ α → ∃ η, η ∈ a ∧ β ∈ η := by
  rw [cofOmega, mem_sep]

section Uniform

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isCard (hf : UT f) : UP fun A c => IsCard (f A c) := by
  unfold IsCard IsOrd SetModel.IsTrans; prove_up

@[defnu] protected theorem UP.isInj (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => IsInj (f A c) (g A c) (h A c) := by unfold IsInj IsFunc; prove_up

@[defnu] protected theorem UP.leC (hf : UT f) (hg : UT g) :
    UP fun A c => f A c ≼ᶜ g A c := by unfold LeC; prove_up

@[defnu] protected theorem UT.cardSucc (hf : UT f) : UT fun A c => cardSucc (f A c) := by
  unfold SetModel.cardSucc; prove_up

@[defnu] protected theorem UP.isClubIn (hf : UT f) (hg : UT g) :
    UP fun A c => IsClubIn (f A c) (g A c) := by unfold IsClubIn; prove_up

@[defnu] protected theorem UP.isStationary (hf : UT f) (hg : UT g) :
    UP fun A c => IsStationary (f A c) (g A c) := by unfold IsStationary; prove_up

@[defnu] protected theorem UT.cofOmega (hf : UT f) : UT fun A c => cofOmega (f A c) := by
  unfold SetModel.cofOmega; prove_up

end Uniform

/-! ### Infinite cardinals and regular cardinals -/

section ZFC

variable {V : Type u} [L.Structure V]

/-- An infinite cardinal is a limit ordinal. -/
theorem IsCard.isLim [IsZFC V] {κ : V} (hκ : IsCard κ) (h : omega ⊆ κ) :
    IsLim κ := by
  refine ⟨hκ.1, ⟨∅, h _ empty_mem_omega⟩, fun α hα => ?_⟩
  rcases (hκ.1.mem hα).succ.trichotomy hκ.1 with h1 | h1 | h1
  · exact h1
  · exfalso
    have hαO := hκ.1.mem hα
    have hωα : omega ⊆ α := (isOrd_omega.subset_iff hαO).2 (by
      have h2 := (isOrd_omega.subset_iff hκ.1).1 h
      rw [← h1] at h2
      rcases h2 with h2 | h2
      · exact (mem_succ.1 h2)
      · exact (mem_irrefl (omega : V) (by
          conv_rhs => rw [h2]
          exact h2 ▸ isLim_omega.2.2 α (h2 ▸ mem_succ.2 (.inr rfl)))).elim)
    refine hκ.2 α hα (h1 ▸ (succ_leC_square (hωα _ empty_mem_omega)
      (hωα _ (succ_mem_omega empty_mem_omega))).trans (square_leC (leC_of_subset hωα)))
  · rcases mem_succ.1 h1 with h2 | rfl
    · exact (mem_asymm h2 hα).elim
    · exact (mem_irrefl _ hα).elim

/-- An uncountable regular cardinal has no cofinal subset of smaller size. -/
theorem IsReg.not_cofinal [IsZF V] {κ a : V} (hκ : IsReg κ) (hω : omega ∈ κ)
    (ha : a ⊆ κ) (h : SizeLt a κ) : ¬ ∀ α, α ∈ κ → ∃ β, β ∈ a ∧ α ∈ β := fun hcof => by
  obtain ⟨β, hβ, hb⟩ := (hκ.smallCard hω).bounded h (F := fun x => x) (by prove_def) ha
  obtain ⟨γ, hγ, hβγ⟩ := hcof β hβ
  exact mem_asymm hβγ (hb γ hγ)

/-- There is a regular cardinal above every ordinal. -/
theorem exists_isReg_mem [IsZFC V] (γ : V) (hγ : IsOrd γ) : ∃ δ : V, IsReg δ ∧ γ ∈ δ := by
  obtain ⟨δ, hδ, h⟩ := exists_succCard (A := γ ∪ omega)
    (leC_of_subset fun z hz => mem_union.2 (.inr hz))
  exact ⟨δ, hδ.1, (h γ).2 ⟨hγ, leC_of_subset fun z hz => mem_union.2 (.inl hz)⟩⟩

end ZFC

/-! ### The two forms of closed unbounded sets -/

section Club

variable {V : Type u} [L.Structure V] [IsZF V]

/-- For an ordinal `δ`, the closed unbounded subsets of `δ` are those of `SetModel.IsClub`. -/
theorem isClubIn_iff_isClub {C δ : V} (hδ : IsOrd δ) : IsClubIn C δ ↔ IsClub δ C :=
  and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun _ hα =>
    imp_congr_left ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ =>
      isOrd_empty.mem_of_subset_of_mem (hδ.mem hα) (fun z hz => (notMem_empty z hz).elim) h⟩

end Club

end SetModel
