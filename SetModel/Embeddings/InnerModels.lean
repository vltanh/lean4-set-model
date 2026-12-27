module

public import SetModel.Embeddings.Cofinality
public import SetModel.OrdinalDefinability.HOD

/-!
# Cardinal notions of an inner model, and elementary embeddings of the universe

For a class `N` that contains all ordinals, the notions of a regular cardinal, of a successor
cardinal and of the size of a set are relativized to `N` by restricting the functions in their
definitions to elements of `N`. The bridges `isRegIn_iff`, `isCardIn_iff`, `isSuccCardIn_iff` and
`sizeLtIn_iff` show that, for a transitive class that is a model of ZF, this is their truth in the
structure `(N, ∈)`.

* `IsRegIn N κ`, `IsCardIn N κ`, `SizeLtIn N x κ`, `cardSuccIn N x`, `IsSuccCardIn N κ`.
* `HasCoverProperty N κ α`: the pair `(N, V)` has the `(ω₁, κ)`-cover property at `α`.
* `IsEmbedding j M`: `j` is an elementary embedding of the universe in the transitive class `M`.
* `HD.sizeLtIn`: a set of ordinals in `HOD_{Y}` of size less than a cardinal has size less than this
  cardinal in `HOD_{Y}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `κ` is an infinite regular cardinal in the class `N`. -/
def IsRegIn (N : V → Prop) (κ : V) : Prop :=
  IsLim κ ∧ ∀ α, α ∈ κ → ∀ f, N f → IsFunc f α κ → ∃ β, β ∈ κ ∧ ∀ ξ, ξ ∈ α → app f ξ ∈ β

/-- `κ` is a cardinal in the class `N`. -/
def IsCardIn (N : V → Prop) (κ : V) : Prop :=
  IsOrd κ ∧ ∀ α, α ∈ κ → ¬ ∃ f, N f ∧ IsInj f κ α

/-- The set `x` has size less than `κ` in the class `N`. -/
def SizeLtIn (N : V → Prop) (x κ : V) : Prop := ∃ α, α ∈ κ ∧ ∃ f, N f ∧ IsInj f x α

/-- The least ordinal that does not inject into `x` by an element of the class `N`. For an infinite
cardinal `κ` of `N` this is `κ⁺` in the sense of `N`. -/
noncomputable def cardSuccIn (N : V → Prop) (x : V) : V := lst fun μ => ¬ ∃ f, N f ∧ IsInj f μ x

/-- `κ` is a successor cardinal in the class `N`. -/
def IsSuccCardIn (N : V → Prop) (κ : V) : Prop := ∃ μ, IsCardIn N μ ∧ κ = cardSuccIn N μ

/-- The pair `(N, V)` has the **`(ω₁, κ)`-cover property at `α`**: every countable subset of `α` is
covered by a subset of `α` that belongs to `N` and has size less than `κ` in `N`. -/
def HasCoverProperty (N : V → Prop) (κ α : V) : Prop :=
  ∀ σ, σ ⊆ α → σ ≼ᶜ omega → ∃ τ, N τ ∧ τ ⊆ α ∧ σ ⊆ τ ∧ SizeLtIn N τ κ

/-- The function `j` is an elementary embedding of the universe in the transitive class `M`. The
function and the class are definable with parameters, and the elementarity is that of each formula
of the language of set theory. -/
structure IsEmbedding (j : V → V) (M : V → Prop) : Prop where
  def_j : DT fun c : Fin 1 → V => j (c 0)
  def_M : DP fun c : Fin 1 → V => M (c 0)
  trans : ∀ x y, M x → y ∈ x → M y
  mem : ∀ x, M (j x)
  elem : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V),
    RC M φ (fun i => j (c i)) ↔ φ.Realize Empty.elim c

/-- The set `x` belongs to `HOD_{y}` in the sense of the class `M`. -/
def HODIn (M : V → Prop) [IsZF (classSub M)] (y x : V) : Prop :=
  ∃ (hy : M y) (hx : M x), HD (⟨y, hy⟩ : classSub M) ⟨x, hx⟩

/-- `S` is stationary in `δ` in the sense of the class `M`: it meets every closed unbounded subset
of `δ` that belongs to `M`. -/
def IsStationaryIn (M : V → Prop) (S δ : V) : Prop :=
  ∀ C, M C → IsClubIn C δ → ∃ α, α ∈ S ∧ α ∈ C

section Bridges

variable {N : V → Prop} [IsZF (classSub N)] (htr : ∀ x y, N x → y ∈ x → N y)

include htr

/-- Regularity in `N` is regularity in the structure `(N, ∈)`. -/
theorem isRegIn_iff (κ : classSub N) : IsRegIn N (κ : V) ↔ IsReg κ := by
  let e := classEmb htr
  have he : ∀ x : classSub N, e x = (x : V) := classEmb_apply htr
  unfold IsRegIn IsReg
  rw [← he κ, e.isLim_iff]
  refine and_congr_right fun _ => ⟨fun h α hα f hf => ?_, fun h α hα f hN hf => ?_⟩
  · obtain ⟨β, hβ, h1⟩ := h (e α) (e.mem_iff.2 hα) (e f) f.property (e.isFunc_iff.2 hf)
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    exact ⟨β, hβ', fun ξ hξ => by simpa using e.mem_iff.1 (by
      have := h1 (e ξ) (e.mem_iff.2 hξ); rwa [← e.map_app] at this)⟩
  · obtain ⟨α, hα', rfl⟩ := e.mem_map.1 hα
    obtain ⟨β, hβ, h1⟩ := h α hα' ⟨f, hN⟩ (e.isFunc_iff.1 (by rwa [he]))
    refine ⟨e β, e.mem_iff.2 hβ, e.forall_mem.2 fun ξ hξ => ?_⟩
    have := e.mem_iff.2 (h1 ξ hξ)
    rwa [e.map_app, he ⟨f, hN⟩] at this

/-- Being a cardinal in `N` is being a cardinal in the structure `(N, ∈)`. -/
theorem isCardIn_iff (κ : classSub N) : IsCardIn N (κ : V) ↔ IsCard κ := by
  let e := classEmb htr
  have he : ∀ x : classSub N, e x = (x : V) := classEmb_apply htr
  unfold IsCardIn IsCard LeC
  rw [← he κ, e.isOrd_iff]
  refine and_congr_right fun _ => ⟨fun h α hα ⟨f, hf⟩ => ?_, fun h α hα ⟨f, hN, hf⟩ => ?_⟩
  · exact h (e α) (e.mem_iff.2 hα) ⟨e f, f.property, e.isInj_iff.2 hf⟩
  · obtain ⟨α, hα', rfl⟩ := e.mem_map.1 hα
    exact h α hα' ⟨⟨f, hN⟩, e.isInj_iff.1 (by rwa [he])⟩

/-- Size in `N` is size in the structure `(N, ∈)`. -/
theorem sizeLtIn_iff (x κ : classSub N) : SizeLtIn N (x : V) (κ : V) ↔ SizeLt x κ := by
  let e := classEmb htr
  have he : ∀ x : classSub N, e x = (x : V) := classEmb_apply htr
  unfold SizeLtIn SizeLt LeC
  rw [← he κ, ← he x]
  constructor
  · rintro ⟨α, hα, f, hN, hf⟩
    obtain ⟨α, hα', rfl⟩ := e.mem_map.1 hα
    exact ⟨α, hα', ⟨f, hN⟩, e.isInj_iff.1 (by rwa [he])⟩
  · rintro ⟨α, hα, f, hf⟩
    exact ⟨e α, e.mem_iff.2 hα, e f, f.property, e.isInj_iff.2 hf⟩

/-- The successor cardinal in `N` is the successor cardinal in the structure `(N, ∈)`. -/
theorem cardSuccIn_coe (x : classSub N) :
    cardSuccIn N (x : V) = ((cardSucc x : classSub N) : V) := by
  let e := classEmb htr
  have he : ∀ x : classSub N, e x = (x : V) := classEmb_apply htr
  have hP : ∀ μ : classSub N, (∃ f, N f ∧ IsInj f (μ : V) (x : V)) ↔ μ ≼ᶜ x := fun μ => by
    rw [← he μ, ← he x]
    exact ⟨fun ⟨f, hN, hf⟩ => ⟨⟨f, hN⟩, e.isInj_iff.1 (by rwa [he])⟩,
      fun ⟨f, hf⟩ => ⟨e f, f.property, e.isInj_iff.2 hf⟩⟩
  obtain ⟨κ, hκ, h1⟩ := exists_hartogs x
  have h2 : ¬ κ ≼ᶜ x := fun h => mem_irrefl κ ((h1 κ).2 ⟨hκ.1, h⟩)
  obtain ⟨h3, h4, h5⟩ := lst_spec (P := fun μ => ¬ μ ≼ᶜ x) hκ.1 h2
  refine (lst_eq_iff.2 (.inl ⟨?_, fun h => h4 ((hP _).1 h), fun γ hγ h => ?_⟩)).symm
  · exact (he _ ▸ e.isOrd_iff.2 h3 : IsOrd ((cardSucc x : classSub N) : V))
  · have hN : N γ := htr _ _ (cardSucc x).property hγ
    exact h5 ⟨γ, hN⟩ (coe_mem_coe.1 hγ) fun h' => h ((hP ⟨γ, hN⟩).2 h')

/-- Being a successor cardinal in `N` is being one in the structure `(N, ∈)`, for a class `N` that
contains all ordinals. -/
theorem isSuccCardIn_iff (hO : ∀ α, IsOrd α → N α) (κ : classSub N) :
    IsSuccCardIn N (κ : V) ↔ ∃ μ : classSub N, IsCard μ ∧ κ = cardSucc μ := by
  constructor
  · rintro ⟨μ, hμ, h⟩
    exact ⟨⟨μ, hO μ hμ.1⟩, (isCardIn_iff htr ⟨μ, hO μ hμ.1⟩).1 hμ,
      Subtype.ext (h.trans (cardSuccIn_coe htr ⟨μ, hO μ hμ.1⟩))⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨μ, (isCardIn_iff htr μ).2 hμ, (cardSuccIn_coe htr μ).symm⟩

/-- Being closed and unbounded is absolute for the transitive class `N`. -/
theorem isClubIn_iff (C δ : classSub N) : IsClubIn (C : V) (δ : V) ↔ IsClubIn C δ := by
  let e := classEmb htr
  have he : ∀ x : classSub N, e x = (x : V) := classEmb_apply htr
  unfold IsClubIn
  rw [← he C, ← he δ, e.subset_iff, e.forall_mem, e.forall_mem]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · refine forall_congr' fun α => imp_congr_right fun _ => ?_
    exact (e.exists_mem (P := fun β => e α ∈ β)).trans (exists_congr fun β => by rw [e.mem_iff])
  · refine forall_congr' fun α => imp_congr_right fun _ => ?_
    rw [← e.map_empty, e.mem_iff, e.mem_iff, e.forall_mem]
    refine imp_congr_right fun _ => imp_congr_left (forall_congr' fun β =>
      imp_congr_right fun _ => ?_)
    exact (e.exists_mem (P := fun η => η ∈ e α ∧ e β ∈ η)).trans
      (exists_congr fun η => by rw [e.mem_iff, e.mem_iff])

/-- Stationarity in `N` is stationarity in the structure `(N, ∈)`. -/
theorem isStationaryIn_iff (S δ : classSub N) :
    IsStationaryIn N (S : V) (δ : V) ↔ IsStationary S δ := by
  constructor
  · intro h C hC
    obtain ⟨α, h1, h2⟩ := h C C.property ((isClubIn_iff htr C δ).2 hC)
    exact ⟨⟨α, htr _ _ C.property h2⟩, coe_mem_coe.1 h1, coe_mem_coe.1 h2⟩
  · intro h C hN hC
    obtain ⟨α, h1, h2⟩ := h ⟨C, hN⟩ ((isClubIn_iff htr ⟨C, hN⟩ δ).1 hC)
    exact ⟨α, coe_mem_coe.2 h1, coe_mem_coe.2 h2⟩

end Bridges

/-! ### Order types -/

section OrderType

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The order type of a set of ordinals of size less than the cardinal `l` is less than `l`. -/
theorem otp_mem {c l : V} (hl : IsCard l) (hc : ∀ α, α ∈ c → IsOrd α) (h : SizeLt c l) :
    col c c ∈ l := by
  refine ((isOrd_otp hc).mem_or_subset hl.1).resolve_right fun h1 => ?_
  obtain ⟨α, hα, h2⟩ := h
  refine hl.2 α hα ((leC_of_subset h1).trans (.trans ?_ h2))
  rw [col_eq]
  exact (repl_leC _).trans (leC_of_subset fun z hz => (mem_inter.1 hz).1)

/-- A set of ordinals in `HOD_{Y}` of size less than the cardinal `κ` has size less than `κ` in
`HOD_{Y}`: it is isomorphic to its order type, and the isomorphism belongs to `HOD_{Y}`. -/
theorem HD.sizeLtIn {Y T κ : V} (hT : HD Y T) (hTo : ∀ α, α ∈ T → IsOrd α)
    (hκ : IsCard κ) (h : SizeLt T κ) : SizeLtIn (HD Y) T κ := by
  have h1 := otp_mem hκ hTo h
  have hfn : IsFunc (lam T fun ξ => col T ξ) T (col T T) :=
    (isFn_lam _).isFunc fun ξ hξ => by rw [app_lam hξ]; exact col_mem_col hξ hξ
  refine ⟨col T T, h1, lam T fun ξ => col T ξ, ?_, hfn, fun ξ η hξ hη h2 => ?_⟩
  · refine HD.of_subset_prod (isOrd_rk T) (hκ.1.mem h1) (fun z hz => ?_)
      (hT.isOD.op₁ (F := fun _ T => lam T fun ξ => col T ξ) (by prove_up))
    obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_prod.1 (hfn.1 z hz)
    exact opair_mem_prod.2 ⟨by simpa [rk_ord (hTo ξ hξ)] using rk_mem hξ, hη⟩
  · rw [app_lam hξ, app_lam hη] at h2
    exact (isExt_of_isOrd hTo).col_inj hξ hη h2

end OrderType

end SetModel
