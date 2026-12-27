module

public import SetModel.Embeddings.InnerModels
public import SetModel.Embeddings.StationarySets
public import SetModel.StationaryTower.HullPair

/-!
# Solovay's splitting theorem in `HOD_{Y}`

Let `κ` be an uncountable regular cardinal that is a successor cardinal in `HOD_{Y}`. Then
`κ ∩ cof(ω)` is the disjoint union of `κ` many stationary sets, by a sequence that belongs to
`HOD_{Y}`. Solovay's theorem splits every stationary subset of a regular cardinal. For successor
cardinals the argument with an Ulam matrix is enough, and here the matrix is in `HOD_{Y}`.

Let `κ = μ⁺` in `HOD_{Y}`. This class contains a sequence of injections `e_β : β → μ`, for `β < κ`.
For `η < κ` and `ξ < μ` let `S_{η,ξ}` be the set of the `β` in `κ ∩ cof(ω)` with `η < β` and
`e_β(η) = ξ`. By Fodor's lemma, for every `η` some `S_{η,ξ}` is stationary, and then one `ξ` works
for unboundedly many `η`. For this `ξ` the stationary sets among the `S_{η,ξ}` are disjoint, there
are `κ` many of them, and they are definable from `Y` and ordinals. The rest of `κ ∩ cof(ω)` is
added to the first one.

## References

* R. M. Solovay, *Real-valued measurable cardinals*, in: Axiomatic Set Theory, Proc. Sympos. Pure
  Math. 13, Part I (1971), 397–428. The theorem.
* S. Ulam, *Zur Masstheorie in der allgemeinen Mengenlehre*, Fund. Math. 16 (1930), 140–150. The
  matrix.
* T. Jech, *Set Theory*, third millennium edition (2003): Theorem 8.10 (the theorem), Lemmas 10.12
  to 10.14 (the matrix).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### The matrix -/

section Matrix

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The entry `S_{η,ξ}` of the matrix of the injections `E`. -/
noncomputable def ulam (κ E η ξ : V) : V :=
  sep (cofOmega κ) fun β => η ∈ β ∧ app (app E β) η = ξ

@[defn] protected theorem DT.ulam {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DT fun c => ulam (f c) (g c) (h c) (k c) := by
  unfold SetModel.ulam; prove_def

theorem mem_ulam {κ E η ξ β : V} :
    β ∈ ulam κ E η ξ ↔ β ∈ cofOmega κ ∧ η ∈ β ∧ app (app E β) η = ξ := mem_sep

/-- The indices `η` such that `S_{η,ξ}` is stationary. -/
noncomputable def ulamIndex (κ E ξ : V) : V := sep κ fun η => IsStationary (ulam κ E η ξ) κ

@[defn] protected theorem DT.ulamIndex {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => ulamIndex (f c) (g c) (h c) := by
  unfold SetModel.ulamIndex; prove_def

theorem mem_ulamIndex {κ E ξ η : V} :
    η ∈ ulamIndex κ E ξ ↔ η ∈ κ ∧ IsStationary (ulam κ E η ξ) κ := mem_sep

/-- The partition of `κ ∩ cof(ω)` given by the stationary entries `S_{η,ξ}`. The piece with the
index `i` is the `i`-th stationary entry, and the rest is added to the piece with the index `0`. -/
noncomputable def ulamPartition (κ E ξ : V) : V := lam κ fun i => sep (cofOmega κ) fun β =>
  (∃ η, η ∈ ulamIndex κ E ξ ∧ col (ulamIndex κ E ξ) η = i ∧ β ∈ ulam κ E η ξ) ∨
    (i = ∅ ∧ ∀ η, η ∈ ulamIndex κ E ξ → β ∉ ulam κ E η ξ)

theorem isFn_ulamPartition {κ E ξ : V} : IsFn (ulamPartition κ E ξ) κ := isFn_lam _

theorem mem_ulamPartition {κ E ξ i β : V} (hi : i ∈ κ) : β ∈ app (ulamPartition κ E ξ) i ↔
    β ∈ cofOmega κ ∧ ((∃ η, η ∈ ulamIndex κ E ξ ∧ col (ulamIndex κ E ξ) η = i ∧
      β ∈ ulam κ E η ξ) ∨ (i = ∅ ∧ ∀ η, η ∈ ulamIndex κ E ξ → β ∉ ulam κ E η ξ)) := by
  rw [ulamPartition, app_lam hi, mem_sep]

section Uniform

variable {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.ulam (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) :
    UT fun A c => ulam (f A c) (g A c) (h A c) (k A c) := by
  unfold SetModel.ulam; prove_up

@[defnu] protected theorem UT.ulamIndex (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => ulamIndex (f A c) (g A c) (h A c) := by
  unfold SetModel.ulamIndex; prove_up

@[defnu] protected theorem UT.ulamPartition (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => ulamPartition (f A c) (g A c) (h A c) := by
  unfold SetModel.ulamPartition; prove_up

end Uniform

end Matrix

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- If `κ` is the cardinal successor of `μ` in `HOD_{Y}`, then `HOD_{Y}` contains a sequence of
injections of the ordinals below `κ` in `μ`. -/
theorem exists_injections {Y κ μ : V} (hκ : κ = cardSuccIn (HD Y) μ) (hμ : IsOrd μ) (h0 : ∅ ∈ κ) :
    μ ∈ κ ∧ ∃ E, HD Y E ∧ IsFn E κ ∧ ∀ β, β ∈ κ → IsInj (app E β) β μ := by
  obtain ⟨hκO, h1, h2⟩ : IsOrd κ ∧ (¬ ∃ f, HD Y f ∧ IsInj f κ μ) ∧
      ∀ γ, γ ∈ κ → ¬ ¬ ∃ f, HD Y f ∧ IsInj f γ μ := by
    rcases lst_eq_iff.1 hκ with h | ⟨-, h⟩
    · exact h
    · rw [h] at h0; exact (notMem_empty _ h0).elim
  let e := HM.emb Y
  obtain ⟨κ', hκ'⟩ := HM.exists_ord Y hκO
  obtain ⟨μ', hμ'⟩ := HM.exists_ord Y hμ
  constructor
  · refine (hμ.mem_or_subset hκO).resolve_right fun h => h1 ?_
    obtain ⟨f, hf⟩ : κ' ≼ᶜ μ' := leC_of_subset fun z hz => by
      have := h (e z) (by rw [← hκ']; exact e.mem_iff.2 hz)
      rw [← hμ'] at this
      exact e.mem_iff.1 this
    refine ⟨e f, f.property, ?_⟩
    rw [← hκ', ← hμ']; exact e.isInj_iff.2 hf
  · obtain ⟨E, hE, hE'⟩ := exists_fn (R := fun β f => IsInj f β μ') κ' fun β hβ => by
      obtain ⟨f, hf, hfi⟩ := not_not.1 (h2 (e β) (by rw [← hκ']; exact e.mem_iff.2 hβ))
      refine ⟨⟨f, hf⟩, e.isInj_iff.1 ?_⟩
      rw [hμ']; exact hfi
    refine ⟨e E, E.property, by rw [← hκ']; exact e.isFn_iff.2 hE, fun β hβ => ?_⟩
    rw [← hκ'] at hβ
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    rw [← e.map_app, ← hμ']
    exact e.isInj_iff.2 (hE' β hβ')

/-- For some `ξ` there are unboundedly many stationary entries `S_{η,ξ}`. -/
theorem exists_ulamIndex_cofinal {κ μ E : V} (hκ : SmallCard κ) (hμ : μ ∈ κ)
    (hE : ∀ β, β ∈ κ → IsInj (app E β) β μ) :
    ∃ ξ, IsOrd ξ ∧ ∀ α, α ∈ κ → ∃ η, η ∈ ulamIndex κ E ξ ∧ α ∈ η := by
  have hO := hκ.isOrd
  -- every row has a stationary entry
  have h1 : ∀ η, η ∈ κ → ∃ ξ, ξ ∈ μ ∧ IsStationary (ulam κ E η ξ) κ := fun η hη => by
    have hT : ∀ β, β ∈ sep (cofOmega κ) (fun β => η ∈ β) ↔ β ∈ cofOmega κ ∧ η ∈ β :=
      fun β => mem_sep
    have h2 : ∀ β, β ∈ cofOmega κ → η ∈ β → app (app E β) η ∈ μ := fun β hβ h =>
      (hE β (mem_cofOmega.1 hβ).1).1.app_mem h
    obtain ⟨ξ, -, h3⟩ := ((isStationary_cofOmega hκ).tail hκ hη).fodor hκ hμ
      (h := fun β => app (app E β) η) fun β hβ => .inr (h2 β ((hT β).1 hβ).1 ((hT β).1 hβ).2)
    have h4 : IsStationary (ulam κ E η ξ) κ := h3.mono fun β hβ => by
      obtain ⟨h5, h6⟩ := (mem_sep (P := fun β => app (app E β) η = ξ)).1 hβ
      exact mem_ulam.2 ⟨((hT β).1 h5).1, ((hT β).1 h5).2, h6⟩
    obtain ⟨β, hβ, -⟩ := h4.exists_mem hκ hη
    obtain ⟨h5, h6, h7⟩ := mem_ulam.1 hβ
    exact ⟨ξ, h7 ▸ h2 β h5 h6, h4⟩
  -- one column has stationary entries in unboundedly many rows
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun η ξ => ξ ∈ μ ∧ IsStationary (ulam κ E η ξ) κ) κ h1
  obtain ⟨ξ, hξ, h2⟩ := (isStationary_self hκ).fodor hκ hμ (h := fun η => app g η)
    fun η hη => .inr (hg η hη).1
  refine ⟨ξ, hO.mem hξ, fun α hα => ?_⟩
  obtain ⟨η, hη, -, hαη⟩ := h2.exists_mem hκ hα
  obtain ⟨h3, h4⟩ := (mem_sep (P := fun η => app g η = ξ)).1 hη
  exact ⟨η, mem_ulamIndex.2 ⟨h3, h4 ▸ (hg η h3).2⟩, hαη⟩

/-- An unbounded subset of a regular cardinal `κ` has order type `κ`. -/
theorem otp_eq_of_cofinal {κ A : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hA : A ⊆ κ)
    (hcof : ∀ α, α ∈ κ → ∃ η, η ∈ A ∧ α ∈ η) : col A A = κ := by
  have hO := hκ.1.1
  have hAO : ∀ η, η ∈ A → IsOrd η := fun η hη => hO.mem (hA η hη)
  have h1 : col A A ⊆ κ := fun z hz => by
    obtain ⟨η, hη, -, rfl⟩ := mem_col.1 hz
    obtain ⟨h2, h3⟩ := (hAO η hη).col (A := A)
    exact h2.mem_of_subset_of_mem hO h3 (hA η hη)
  by_contra hne
  have h2 := (isOrd_otp hAO).mem_of_subset hO h1 hne
  refine hκ.not_cofinal hω hA ⟨_, h2, leC_of (F := fun η => col A η)
    (fun η hη => col_mem_col hη hη) fun η η' hη hη' h =>
      (isExt_of_isOrd hAO).col_inj hη hη' h⟩ hcof

theorem hD_ulamPartition {Y κ E ξ : V} (hκ : IsOrd κ) (hE : HD Y E) (hξ : IsOrd ξ) :
    HD Y (ulamPartition κ E ξ) := by
  have h1 : IsOD Y (ulamPartition κ E ξ) :=
    .op₃ (F := fun _ κ E ξ => ulamPartition κ E ξ) (by prove_up) (.ord hκ) hE.isOD (.ord hξ)
  refine .of_subset h1 fun u hu => ?_
  obtain ⟨i, hi, rfl⟩ := isFn_ulamPartition.mem_iff.1 hu
  refine (HD.ord (hκ.mem hi)).opair (.of_subset (h1.op₂ (F := fun _ f x => app f x) (by prove_up)
    (.ord (hκ.mem hi))) fun β hβ => ?_)
  exact .ord (hκ.mem (mem_cofOmega.1 ((mem_ulamPartition hi).1 hβ).1).1)

/-- **Solovay's fact** (`fact:Solovay`): if the uncountable regular cardinal `κ` is a successor
cardinal in `HOD_{Y}`, then there is a partition of `κ ∩ cof(ω)` into `κ` many stationary subsets
that is an element of `HOD_{Y}`. -/
theorem solovay_splitting {Y κ : V} (hκ : IsReg κ) (hω : omega ∈ κ)
    (hs : IsSuccCardIn (HD Y) κ) :
    ∃ S, HD Y S ∧ IsFn S κ ∧ (∀ ξ, ξ ∈ κ → app S ξ ⊆ cofOmega κ ∧ IsStationary (app S ξ) κ) ∧
      (∀ ξ, ξ ∈ κ → ∀ η, η ∈ κ → ∀ α, α ∈ app S ξ → α ∈ app S η → ξ = η) ∧
      ∀ α, α ∈ cofOmega κ → ∃ ξ, ξ ∈ κ ∧ α ∈ app S ξ := by
  have hκs := hκ.smallCard hω
  have hO := hκ.1.1
  obtain ⟨μ, hμ, hκμ⟩ := hs
  obtain ⟨hμκ, E, hEY, -, hE⟩ := exists_injections hκμ hμ.1 (empty_mem_lim hκ.1)
  obtain ⟨ξ, hξ, hcof⟩ := exists_ulamIndex_cofinal hκs hμκ hE
  have hA : ulamIndex κ E ξ ⊆ κ := fun η hη => (mem_ulamIndex.1 hη).1
  have hotp := otp_eq_of_cofinal hκ hω hA hcof
  refine ⟨ulamPartition κ E ξ, hD_ulamPartition hO hEY hξ, isFn_ulamPartition,
    fun i hi => ⟨fun β hβ => ((mem_ulamPartition hi).1 hβ).1, ?_⟩, fun i hi i' hi' β hβ hβ' => ?_,
    fun β hβ => ?_⟩
  · rw [← hotp] at hi
    obtain ⟨η, hη, -, rfl⟩ := mem_col.1 hi
    refine (mem_ulamIndex.1 hη).2.mono fun β hβ => ?_
    rw [hotp] at hi
    exact (mem_ulamPartition hi).2 ⟨(mem_ulam.1 hβ).1, .inl ⟨η, hη, rfl, hβ⟩⟩
  · obtain ⟨hβκ, h1⟩ := (mem_ulamPartition hi).1 hβ
    obtain ⟨-, h2⟩ := (mem_ulamPartition hi').1 hβ'
    rcases h1 with ⟨η, hη, rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨η', hη', rfl, h2⟩ | ⟨rfl, h2⟩
    · obtain ⟨-, h3, h4⟩ := mem_ulam.1 h1
      obtain ⟨-, h5, h6⟩ := mem_ulam.1 h2
      rw [(hE β (mem_cofOmega.1 hβκ).1).2 η η' h3 h5 (h4.trans h6.symm)]
    · exact (h2 η hη h1).elim
    · exact (h1 η' hη' h2).elim
    · rfl
  · by_cases h : ∃ η, η ∈ ulamIndex κ E ξ ∧ β ∈ ulam κ E η ξ
    · obtain ⟨η, hη, h⟩ := h
      have hi := col_mem_col hη hη
      rw [hotp] at hi
      exact ⟨_, hi, (mem_ulamPartition hi).2 ⟨hβ, .inl ⟨η, hη, rfl, h⟩⟩⟩
    · exact ⟨∅, empty_mem_lim hκ.1, (mem_ulamPartition (empty_mem_lim hκ.1)).2
        ⟨hβ, .inr ⟨rfl, fun η hη h' => h ⟨η, hη, h'⟩⟩⟩⟩

end SetModel
