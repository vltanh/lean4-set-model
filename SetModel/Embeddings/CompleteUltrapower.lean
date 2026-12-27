module

public import SetModel.Embeddings.ClassEmbeddings
public import SetModel.SetTheory.Mostowski
public import SetModel.SetTheory.ModelsOfZFC
public import SetModel.UniversallyBaire.Trees

/-!
# The ultrapower of the universe by an `ω₁`-complete ultrafilter

Let `U` be an `ω₁`-complete ultrafilter on the set `S`, in a model `V` of ZFC. The functions on `S`
are compared modulo `U`. The membership relation modulo `U` is well-founded by the
`ω₁`-completeness, and the ultrapower is identified with its transitive collapse: `cl U S f` is the
element represented by the function `f`, and `Ult U S` is the class of these elements.

* `mem_cl`, `cl_eq_iff`: membership and equality of the represented elements.
* `los`: **Łoś's theorem**.
* `isEmbedding_ultrapower`: the map that sends `x` to the element represented by the constant
  function with value `x` is an elementary embedding of the universe in the class `Ult U S`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- `U` is an `ω₁`-complete ultrafilter on the set `S`. -/
structure IsCompleteUltrafilter (U S : V) : Prop where
  subset : ∀ A, A ∈ U → A ⊆ S
  empty_notMem : ∅ ∉ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ S → B ∈ U
  ultra : ∀ A, A ⊆ S → A ∈ U ∨ S \ A ∈ U
  complete : ∀ f, IsFunc f omega U → sep S (fun s => ∀ k, k ∈ (omega : V) → s ∈ app f k) ∈ U

/-- The predicate `P` holds at almost all elements of `S`. -/
def AE (U S : V) (P : V → Prop) : Prop := sep S P ∈ U

@[defn] protected theorem DP.ae {f g : (Fin n → V) → V} {P : (Fin n → V) → V → Prop} (hf : DT f)
    (hg : DT g) (hP : DP fun c : Fin (n + 1) → V => P (Fin.init c) (c (Fin.last n))) :
    DP fun c => AE (f c) (g c) (P c) := DP.mem (DT.sep hg hP) hf

namespace IsCompleteUltrafilter

variable {U S : V} (hU : IsCompleteUltrafilter U S) {P Q : V → Prop}

include hU

theorem self_mem : S ∈ U := by
  rcases hU.ultra ∅ (fun z hz => absurd hz (notMem_empty z)) with h | h
  · exact absurd h hU.empty_notMem
  · exact hU.mono _ _ h (fun z hz => (mem_sdiff.1 hz).1) fun _ h => h

theorem ae_mono (h : AE U S P) (hi : ∀ s, s ∈ S → P s → Q s)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : AE U S Q :=
  hU.mono _ _ h (fun s hs => by
    have h1 := (mem_sep hP).1 hs; exact (mem_sep hQ).2 ⟨h1.1, hi s h1.1 h1.2⟩)
    fun s hs => ((mem_sep hQ).1 hs).1

theorem ae_of_forall (h : ∀ s, s ∈ S → P s)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : AE U S P :=
  hU.mono _ _ hU.self_mem (fun s hs => (mem_sep hP).2 ⟨hs, h s hs⟩) fun _ hs =>
    ((mem_sep hP).1 hs).1

theorem ae_exists (h : AE U S P) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    ∃ s, s ∈ S ∧ P s := by
  by_contra hcon
  push Not at hcon
  have : sep S P = ∅ := eq_empty_iff.2 fun s hs =>
      hcon s ((mem_sep hP).1 hs).1 ((mem_sep hP).1 hs).2
  exact hU.empty_notMem (this ▸ h)

theorem ae_omega {P : V → V → Prop} (h : ∀ k, k ∈ (omega : V) → AE U S (P k))
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    AE U S fun s => ∀ k, k ∈ (omega : V) → P k s := by
  have hP' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ hP hf hg
  have hf : IsFunc (lam omega fun k => sep S (P k)) omega U :=
    (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact h k hk
  have h1 := hU.complete _ hf
  refine hU.mono _ _ h1 (fun s hs => ?_) fun s hs => ((mem_sep).1 hs).1
  obtain ⟨hs, h2⟩ := (mem_sep).1 hs
  refine (mem_sep).2 ⟨hs, fun k hk => ?_⟩
  have h3 := h2 k hk
  rw [app_lam hk] at h3
  exact ((mem_sep).1 h3).2

theorem ae_and (h : AE U S P) (h' : AE U S Q)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : AE U S fun s => P s ∧ Q s := by
  have hP' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  have hQ' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => Q (f c) := fun hf => DP.comp₁ hQ hf
  have h1 := hU.ae_omega (P := fun k s => (k = ∅ → P s) ∧ (k ≠ ∅ → Q s)) (fun k hk => by
    by_cases h0 : k = ∅
    · exact hU.ae_mono h fun s _ hs => ⟨fun _ => hs, fun h => absurd h0 h⟩
    · exact hU.ae_mono h' fun s _ hs => ⟨fun h => absurd h h0, fun _ => hs⟩)
  exact hU.ae_mono h1 fun s _ hs => ⟨(hs ∅ empty_mem_omega).1 rfl,
    (hs (succ ∅) (succ_mem_omega empty_mem_omega)).2 (succ_ne_empty _)⟩

theorem ae_not (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    AE U S (fun s => ¬ P s) ↔ ¬ AE U S P := by
  have hP' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  constructor
  · intro h h'
    obtain ⟨s, -, h1, h2⟩ := hU.ae_exists (hU.ae_and h h')
    exact h1 h2
  · intro h
    rcases hU.ultra (sep S P) (fun s hs => ((mem_sep).1 hs).1) with h1 | h1
    · exact absurd h1 h
    · refine hU.mono _ _ h1 (fun s hs => ?_) fun s hs => ((mem_sep).1 hs).1
      obtain ⟨h2, h3⟩ := mem_sdiff.1 hs
      exact (mem_sep).2 ⟨h2, fun h4 => h3 ((mem_sep).2 ⟨h2, h4⟩)⟩

theorem nonempty : ∃ s, s ∈ S := by
  obtain ⟨s, hs, -⟩ := hU.ae_exists (hU.ae_of_forall (P := fun s => s = s) fun _ _ => rfl)
  exact ⟨s, hs⟩

end IsCompleteUltrafilter

/-! ### Functions modulo the ultrafilter -/

/-- The functions `f` and `g` are equal almost everywhere. -/
def EqU (U S f g : V) : Prop := AE U S fun s => app f s = app g s

/-- Almost everywhere, `f(s)` is an element of `g(s)`. -/
def MemU (U S f g : V) : Prop := AE U S fun s => app f s ∈ app g s

section Def

variable {f₁ f₂ f₃ f₄ : (Fin n → V) → V}

@[defn] protected theorem DP.eqU (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => EqU (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold EqU; prove_def

@[defn] protected theorem DP.memU (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => MemU (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold MemU; prove_def

end Def

variable {U S f g h : V} (hU : IsCompleteUltrafilter U S)

include hU

theorem EqU.symm (h : EqU U S f g) : EqU U S g f := hU.ae_mono h fun _ _ h => h.symm

theorem EqU.trans (h1 : EqU U S f g) (h2 : EqU U S g h) : EqU U S f h :=
  hU.ae_mono (hU.ae_and h1 h2) fun _ _ h => h.1.trans h.2

theorem MemU.congr_left (h1 : EqU U S f g) : MemU U S f h ↔ MemU U S g h :=
  ⟨fun h2 => hU.ae_mono (hU.ae_and h1 h2) fun _ _ h => h.1 ▸ h.2,
    fun h2 => hU.ae_mono (hU.ae_and h1 h2) fun _ _ h => h.1.symm ▸ h.2⟩

theorem MemU.congr_right (h1 : EqU U S f g) : MemU U S h f ↔ MemU U S h g :=
  ⟨fun h2 => hU.ae_mono (hU.ae_and h1 h2) fun _ _ h => h.1 ▸ h.2,
    fun h2 => hU.ae_mono (hU.ae_and h1 h2) fun _ _ h => h.1.symm ▸ h.2⟩

/-- A function that is almost everywhere below a function in `V_β` is almost everywhere equal to a
function in `V_β`. -/
theorem MemU.exists_norm {β : V} (hβ : IsOrd β) (hf : IsFunc f S (Vs β)) (h : MemU U S g f) :
    ∃ g', IsFunc g' S (Vs β) ∧ EqU U S g' g := by
  obtain ⟨g', hg', h1⟩ := exists_fn (R := fun s x => (app g s ∈ app f s ∧ x = app g s) ∨
    (app g s ∉ app f s ∧ x = ∅)) S fun s _ => by
      by_cases h : app g s ∈ app f s
      · exact ⟨_, .inl ⟨h, rfl⟩⟩
      · exact ⟨_, .inr ⟨h, rfl⟩⟩
  refine ⟨g', hg'.isFunc fun s hs => ?_, hU.ae_mono h fun s hs h2 => ?_⟩
  · rcases h1 s hs with ⟨h2, h3⟩ | ⟨-, h3⟩
    · rw [h3]; exact isTrans_Vs hβ _ (hf.app_mem hs) _ h2
    · rw [h3, mem_Vs hβ]
      have := (mem_Vs hβ).1 (hf.app_mem hs)
      have h0 : rk (∅ : V) = ∅ := rk_ord isOrd_empty
      rw [h0]
      exact isOrd_empty.mem_of_subset_of_mem hβ (fun z hz => absurd hz (notMem_empty z)) this
  · rcases h1 s hs with ⟨-, h3⟩ | ⟨h3, -⟩
    · exact h3
    · exact absurd h2 h3

/-- Membership modulo an `ω₁`-complete ultrafilter is well-founded. -/
theorem exists_memU_minimal {B : V} (hB : ∃ f, f ∈ B) :
    ∃ f, f ∈ B ∧ ∀ g, g ∈ B → ¬ MemU U S g f := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f₀, hf₀⟩ := hB
  obtain ⟨F, hF, -, h1⟩ := exists_dc (S := B) (R := fun _ f g => MemU U S g f) (by prove_def) hf₀
    fun _ _ f hf => hcon f hf
  obtain ⟨s, hs, h2⟩ := hU.ae_exists
    (hU.ae_omega (P := fun k s => app (app F (succ k)) s ∈ app (app F k) s) h1)
  refine not_descending (c := lam B fun f => app f s) (f := F) fun k hk => ?_
  rw [app_lam (hF.app_mem hk), app_lam (hF.app_mem (succ_mem_omega hk))]
  exact h2 k hk

/-! ### The transitive collapse -/

omit hU in
/-- `c` is a collapsing function for the membership modulo `U` on the set `D` of functions. -/
def IsCollU (U S c D : V) : Prop :=
  ∀ f, f ∈ D → ∀ z, z ∈ app c f ↔ ∃ g, g ∈ D ∧ MemU U S g f ∧ z = app c g

omit hU in
@[defn] protected theorem DP.isCollU {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => IsCollU (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold IsCollU; prove_def

theorem exists_isCollU (D : V) : ∃ c, IsCollU U S c D :=
  exists_collapse (R := fun g f => MemU U S g f) (by prove_def) fun _ _ hB =>
    exists_memU_minimal hU hB

theorem IsCollU.eq_of_eqU {c β : V} (hc : IsCollU U S c (funcs S (Vs β)))
    (hf : IsFunc f S (Vs β)) (hg : IsFunc g S (Vs β)) (h : EqU U S f g) : app c f = app c g :=
  SetModel.ext fun z => by
    rw [hc f (mem_funcs.2 hf), hc g (mem_funcs.2 hg)]
    exact exists_congr fun k => and_congr_right fun _ => and_congr_left fun _ =>
      MemU.congr_right hU h

/-- Two collapsing functions agree at the functions at which both are defined. -/
theorem IsCollU.unique {c c' β β' : V} (hβ : IsOrd β) (hβ' : IsOrd β')
    (hc : IsCollU U S c (funcs S (Vs β))) (hc' : IsCollU U S c' (funcs S (Vs β')))
    (hf : IsFunc f S (Vs β)) (hf' : IsFunc f S (Vs β')) : app c f = app c' f := by
  by_contra hne
  obtain ⟨f, h1, hmin⟩ := exists_memU_minimal hU
    (B := sep (funcs S (Vs β)) fun f => f ∈ funcs S (Vs β') ∧ app c f ≠ app c' f)
    ⟨f, (mem_sep).2 ⟨mem_funcs.2 hf, mem_funcs.2 hf', hne⟩⟩
  obtain ⟨hf, hf', hne⟩ := (mem_sep).1 h1
  have key : ∀ g, IsFunc g S (Vs β) → IsFunc g S (Vs β') → MemU U S g f → app c g = app c' g :=
    fun g h2 h3 h4 => by
      by_contra h5
      exact hmin g ((mem_sep).2 ⟨mem_funcs.2 h2, mem_funcs.2 h3, h5⟩) h4
  -- a function below `f` is equal modulo `U` to one with values in both levels
  have hnorm : ∀ g, MemU U S g f → ∃ g', IsFunc g' S (Vs β) ∧ IsFunc g' S (Vs β') ∧
      EqU U S g' g := fun g hg => by
    rcases hβ.mem_or_subset hβ' with h2 | h2
    · obtain ⟨g', h3, h4⟩ := MemU.exists_norm hU hβ (mem_funcs.1 hf) hg
      exact ⟨g', h3, h3.isFn.isFunc fun s hs =>
        Vs_mono hβ hβ' (hβ'.1 _ h2) _ (h3.app_mem hs), h4⟩
    · obtain ⟨g', h3, h4⟩ := MemU.exists_norm hU hβ' (mem_funcs.1 hf') hg
      exact ⟨g', h3.isFn.isFunc fun s hs => Vs_mono hβ' hβ h2 _ (h3.app_mem hs), h3, h4⟩
  refine hne (SetModel.ext fun z => ?_)
  rw [hc f hf, hc' f hf']
  constructor
  · rintro ⟨g, hg, h2, rfl⟩
    obtain ⟨g', h3, h4, h5⟩ := hnorm g h2
    have h6 := (MemU.congr_left hU h5).2 h2
    exact ⟨g', mem_funcs.2 h4, h6, by
      rw [← key g' h3 h4 h6, hc.eq_of_eqU hU (mem_funcs.1 hg) h3 (h5.symm hU)]⟩
  · rintro ⟨g, hg, h2, rfl⟩
    obtain ⟨g', h3, h4, h5⟩ := hnorm g h2
    have h6 := (MemU.congr_left hU h5).2 h2
    exact ⟨g', mem_funcs.2 h3, h6, by
      rw [key g' h3 h4 h6, hc'.eq_of_eqU hU (mem_funcs.1 hg) h4 (h5.symm hU)]⟩

omit hU in
/-- `y` is the value at `f` of a collapsing function. -/
def IsClass (U S f y : V) : Prop :=
  ∃ β c, IsOrd β ∧ f ∈ funcs S (Vs β) ∧ IsCollU U S c (funcs S (Vs β)) ∧ y = app c f

omit hU in
@[defn] protected theorem DP.isClass {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => IsClass (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold IsClass; prove_def

omit hU in
open Classical in
/-- The element of the ultrapower that the function `f` represents. -/
noncomputable def cl (U S f : V) : V := if h : ∃ y, IsClass U S f y then h.choose else ∅

theorem IsClass.unique {y y' : V} (h : IsClass U S f y) (h' : IsClass U S f y') : y = y' := by
  obtain ⟨β, c, hβ, hf, hc, rfl⟩ := h
  obtain ⟨β', c', hβ', hf', hc', rfl⟩ := h'
  exact IsCollU.unique hU hβ hβ' hc hc' (mem_funcs.1 hf) (mem_funcs.1 hf')

omit hU in
theorem exists_isFunc_Vs (hf : IsFn f S) : ∃ β, IsOrd β ∧ IsFunc f S (Vs β) := by
  refine ⟨succ (rk (ran f)), (isOrd_rk _).succ, hf.isFunc fun s hs => ?_⟩
  exact isTrans_Vs (isOrd_rk _).succ _ (mem_Vs_succ_rk _) _ (hf.app_mem hs)

theorem isClass_cl (hf : IsFn f S) : IsClass U S f (cl U S f) := by
  have h : ∃ y, IsClass U S f y := by
    obtain ⟨β, hβ, h1⟩ := exists_isFunc_Vs hf
    obtain ⟨c, hc⟩ := exists_isCollU hU (funcs S (Vs β))
    exact ⟨_, β, c, hβ, mem_funcs.2 h1, hc, rfl⟩
  rw [cl, dite_eq_left h]; exact h.choose_spec

theorem cl_eq_app {c β : V} (hβ : IsOrd β) (hc : IsCollU U S c (funcs S (Vs β)))
    (hf : IsFunc f S (Vs β)) : cl U S f = app c f :=
  (isClass_cl hU hf.isFn).unique hU ⟨β, c, hβ, mem_funcs.2 hf, hc, rfl⟩

/-- Functions that are equal almost everywhere represent the same element. -/
theorem EqU.cl_eq (hf : IsFn f S) (hg : IsFn g S) (h : EqU U S f g) : cl U S f = cl U S g := by
  obtain ⟨β, hβ, h1⟩ := exists_isFunc_Vs hf
  obtain ⟨β', hβ', h2⟩ := exists_isFunc_Vs hg
  have h3 := hβ.union hβ'
  have h1' : IsFunc f S (Vs (β ∪ β')) := hf.isFunc fun s hs =>
    Vs_mono hβ h3 (fun z hz => mem_union.2 (.inl hz)) _ (h1.app_mem hs)
  have h2' : IsFunc g S (Vs (β ∪ β')) := hg.isFunc fun s hs =>
    Vs_mono hβ' h3 (fun z hz => mem_union.2 (.inr hz)) _ (h2.app_mem hs)
  obtain ⟨c, hc⟩ := exists_isCollU hU (funcs S (Vs (β ∪ β')))
  rw [cl_eq_app hU h3 hc h1', cl_eq_app hU h3 hc h2', hc.eq_of_eqU hU h1' h2' h]

/-- The elements of the represented set are represented by the functions that are below `f`. -/
theorem mem_cl {z : V} (hf : IsFn f S) :
    z ∈ cl U S f ↔ ∃ g, IsFn g S ∧ MemU U S g f ∧ z = cl U S g := by
  obtain ⟨β, hβ, h1⟩ := exists_isFunc_Vs hf
  obtain ⟨c, hc⟩ := exists_isCollU hU (funcs S (Vs β))
  rw [cl_eq_app hU hβ hc h1, hc f (mem_funcs.2 h1)]
  constructor
  · rintro ⟨g, hg, h2, rfl⟩
    exact ⟨g, (mem_funcs.1 hg).isFn, h2, (cl_eq_app hU hβ hc (mem_funcs.1 hg)).symm⟩
  · rintro ⟨g, hg, h2, rfl⟩
    obtain ⟨g', h3, h4⟩ := MemU.exists_norm hU hβ h1 h2
    exact ⟨g', mem_funcs.2 h3, (MemU.congr_left hU h4).2 h2, by
      rw [← cl_eq_app hU hβ hc h3, EqU.cl_eq hU h3.isFn hg h4]⟩

theorem dt_cl {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) : DT fun c => cl U S (f c) := by
  have h1 : DT fun c : Fin 1 → V => cl U S (c 0) := by
    refine DT.of_graph ((by prove_def : DP fun c : Fin 2 → V => IsClass U S (c 0) (c 1) ∨
      (¬ ∃ y, IsClass U S (c 0) y) ∧ c 1 = ∅).congr fun c => ?_)
    change c 1 = cl U S (c 0) ↔ _
    by_cases h : ∃ y, IsClass U S (c 0) y
    · have h2 : IsClass U S (c 0) (cl U S (c 0)) := by
        rw [cl, dite_eq_left h]; exact h.choose_spec
      exact ⟨fun h3 => .inl (h3 ▸ h2), fun h3 => h3.elim (fun h3 => h3.unique hU h2)
        fun h3 => absurd h h3.1⟩
    · have h2 : cl U S (c 0) = ∅ := by rw [cl, dite_eq_right h]
      rw [h2]
      exact ⟨fun h3 => .inr ⟨h, h3⟩, fun h3 => h3.elim (fun h3 => absurd ⟨_, h3⟩ h) fun h3 => h3.2⟩
  exact h1.subst (t := ![f]) fun i => by fin_cases i; exact hf

/-- If the values of `g` are not contained in those of `f` almost everywhere, then some function is
below `g` and not below `f`. -/
theorem exists_memU_not_memU (h : AE U S fun s => ¬ app g s ⊆ app f s) :
    ∃ k, IsFn k S ∧ MemU U S k g ∧ ¬ MemU U S k f := by
  obtain ⟨k, hk, h1⟩ := exists_fn (R := fun s x => ¬ app g s ⊆ app f s →
      x ∈ app g s ∧ x ∉ app f s) S fun s _ => by
    by_cases h2 : app g s ⊆ app f s
    · exact ⟨∅, fun h => absurd h2 h⟩
    · have h3 : ∃ x, x ∈ app g s ∧ x ∉ app f s := by
        by_contra h4; push Not at h4; exact h2 h4
      exact h3.imp fun x hx _ => hx
  refine ⟨k, hk, hU.ae_mono h fun s hs h2 => (h1 s hs h2).1, ?_⟩
  exact (hU.ae_not).1 (hU.ae_mono h fun s hs h2 => (h1 s hs h2).2)

/-- Two functions represent the same element exactly if they are equal almost everywhere. -/
theorem cl_eq_iff (hf : IsFn f S) (hg : IsFn g S) : cl U S f = cl U S g ↔ EqU U S f g := by
  refine ⟨fun h => ?_, EqU.cl_eq hU hf hg⟩
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => cl U S (f c) := dt_cl hU
  by_contra hne
  obtain ⟨β, hβ, h1⟩ := exists_isFunc_Vs hf
  obtain ⟨β', hβ', h2⟩ := exists_isFunc_Vs hg
  have h3 := hβ.union hβ'
  have h1' : IsFunc f S (Vs (β ∪ β')) := hf.isFunc fun s hs =>
    Vs_mono hβ h3 (fun z hz => mem_union.2 (.inl hz)) _ (h1.app_mem hs)
  have h2' : IsFunc g S (Vs (β ∪ β')) := hg.isFunc fun s hs =>
    Vs_mono hβ' h3 (fun z hz => mem_union.2 (.inr hz)) _ (h2.app_mem hs)
  obtain ⟨f, hf, hmin⟩ := exists_memU_minimal hU
    (B := sep (funcs S (Vs (β ∪ β'))) fun f => ∃ g, g ∈ funcs S (Vs (β ∪ β')) ∧
      cl U S f = cl U S g ∧ ¬ EqU U S f g)
    ⟨f, (mem_sep).2 ⟨mem_funcs.2 h1', g, mem_funcs.2 h2', h, hne⟩⟩
  obtain ⟨hf, g, hg, h, hne⟩ := (mem_sep).1 hf
  rw [mem_funcs] at hf hg
  -- a function below `f` is equal modulo `U` to every function that represents the same element
  have key : ∀ a b, IsFn a S → IsFn b S → MemU U S a f → MemU U S b g → cl U S a = cl U S b →
      EqU U S a b := fun a b ha hb haf hbg hab => by
    obtain ⟨a', h4, h5⟩ := MemU.exists_norm hU h3 hf haf
    obtain ⟨b', h6, h7⟩ := MemU.exists_norm hU h3 hg hbg
    by_contra h8
    refine hmin a' ((mem_sep).2 ⟨mem_funcs.2 h4, b', mem_funcs.2 h6, ?_, fun h9 => h8 ?_⟩)
      ((MemU.congr_left hU h5).2 haf)
    · rw [EqU.cl_eq hU h4.isFn ha h5, EqU.cl_eq hU h6.isFn hb h7, hab]
    · exact ((h5.symm hU).trans hU h9).trans hU h7
  have hcase : (AE U S fun s => ¬ app f s ⊆ app g s) ∨ AE U S fun s => ¬ app g s ⊆ app f s := by
    by_contra hcon
    rw [not_or, hU.ae_not, hU.ae_not, not_not, not_not] at hcon
    exact hne (hU.ae_mono (hU.ae_and hcon.1 hcon.2) fun s _ hs => Subset.antisymm hs.1 hs.2)
  rcases hcase with h4 | h4
  · obtain ⟨a, ha, h5, h6⟩ := exists_memU_not_memU hU h4
    obtain ⟨b, hb, h7, h8⟩ := (mem_cl hU hg.isFn).1 (h ▸ (mem_cl hU hf.isFn).2 ⟨a, ha, h5, rfl⟩)
    exact h6 ((MemU.congr_left hU (key a b ha hb h5 h7 h8)).2 h7)
  · obtain ⟨b, hb, h5, h6⟩ := exists_memU_not_memU hU h4
    obtain ⟨a, ha, h7, h8⟩ := (mem_cl hU hf.isFn).1 (h ▸ (mem_cl hU hg.isFn).2 ⟨b, hb, h5, rfl⟩)
    exact h6 ((MemU.congr_left hU (key a b ha hb h7 h5 h8.symm)).1 h7)

theorem cl_mem_cl_iff (hf : IsFn f S) (hg : IsFn g S) :
    cl U S g ∈ cl U S f ↔ MemU U S g f := by
  rw [mem_cl hU hf]
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    exact (MemU.congr_left hU ((cl_eq_iff hU hg hk).1 h2)).2 h1
  · exact fun h => ⟨g, hg, h, rfl⟩

/-! ### Łoś's theorem -/

omit hU in
/-- The class of the elements of the ultrapower. -/
def Ult (U S y : V) : Prop := ∃ f, IsFn f S ∧ y = cl U S f

/-- **Łoś's theorem.** A formula is true in the ultrapower at the elements that the functions `F i`
represent exactly if it is true at `F i (s)` for almost all `s`. -/
theorem los {m : ℕ} (φ : L.BoundedFormula Empty m) : ∀ F : Fin m → V, (∀ i, IsFn (F i) S) →
    (RC (Ult U S) φ (fun i => cl U S (F i)) ↔
      AE U S fun s => φ.Realize Empty.elim fun i => app (F i) s) := by
  have hdef : ∀ {m : ℕ} (φ : L.BoundedFormula Empty m) (F : Fin m → V),
      DP fun c : Fin 1 → V => φ.Realize Empty.elim fun i => app (F i) (c 0) := fun φ F =>
    (DP.of_formula φ).subst (t := fun i c => app (F i) (c 0)) fun i => by prove_def
  induction φ with
  | falsum =>
    intro F _
    refine ⟨fun h => h.elim, fun h => ?_⟩
    obtain ⟨s, -, h1⟩ := hU.ae_exists h (hdef .falsum F)
    exact h1.elim
  | equal t₁ t₂ =>
    intro F hF
    rcases t₁ with (e | i) | ⟨e, -⟩
    · exact e.elim
    · rcases t₂ with (e | k) | ⟨e, -⟩
      · exact e.elim
      · exact cl_eq_iff hU (hF i) (hF k)
      · exact e.elim
    · exact e.elim
  | rel r ts =>
    cases r
    intro F hF
    have h1 : (RC (Ult U S) (BoundedFormula.rel (L := L) Rel.mem ts) fun i => cl U S (F i)) ↔
      tv (ts 0) (fun i => cl U S (F i)) ∈ tv (ts 1) (fun i => cl U S (F i)) := Iff.rfl
    have h2 : (fun s => (BoundedFormula.rel (L := L) Rel.mem ts).Realize Empty.elim
        fun i => app (F i) s) = fun s => tv (ts 0) (fun i => app (F i) s) ∈
          tv (ts 1) (fun i => app (F i) s) := funext fun s => propext (realize_rel' _ _ _)
    rw [h1, h2]
    generalize ts 0 = t₁, ts 1 = t₂
    rcases t₁ with (e | i) | ⟨e, -⟩
    · exact e.elim
    · rcases t₂ with (e | k) | ⟨e, -⟩
      · exact e.elim
      · exact cl_mem_cl_iff hU (hF k) (hF i)
      · exact e.elim
    · exact e.elim
  | imp φ ψ ih₁ ih₂ =>
    intro F hF
    have h1 := hdef φ F
    have h2 := hdef ψ F
    have h3 := hdef (φ.imp ψ) F
    refine (imp_congr (ih₁ F hF) (ih₂ F hF)).trans ⟨fun h => ?_, fun h h' => ?_⟩
    · by_cases h4 : AE U S fun s => φ.Realize Empty.elim fun i => app (F i) s
      · exact hU.ae_mono (h h4) (fun s _ hs _ => hs) h2 h3
      · exact hU.ae_mono ((hU.ae_not h1).2 h4) (fun s _ hs hs' => absurd hs' hs) h1.not h3
    · exact hU.ae_mono (hU.ae_and h h' h3 h1) (fun s _ hs => hs.1 hs.2) (h3.and h1) h2
  | @all m φ ih =>
    intro F hF
    have h3 := hdef φ.all F
    have hsn : ∀ (F : Fin m → V) (g s : V), (fun i => app ((Fin.snoc F g : Fin (m + 1) → V) i) s) =
        Fin.snoc (fun i => app (F i) s) (app g s) := fun F g s => by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hcl : ∀ g, (fun i => cl U S ((Fin.snoc F g : Fin (m + 1) → V) i)) =
        Fin.snoc (fun i => cl U S (F i)) (cl U S g) := fun g => by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hfn : ∀ g, IsFn g S → ∀ i, IsFn ((Fin.snoc F g : Fin (m + 1) → V) i) S := fun g hg i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hg
      · simpa using hF i
    have hmain : (RC (Ult U S) φ.all fun i => cl U S (F i)) ↔ ∀ g, IsFn g S →
        AE U S fun s => φ.Realize Empty.elim
          (Fin.snoc (fun i => app (F i) s) (app g s) : Fin (m + 1) → V) := by
      constructor
      · intro h g hg
        have := (ih _ (hfn g hg)).1 (by rw [hcl]; exact h _ ⟨g, hg, rfl⟩)
        simpa only [hsn] using this
      · rintro h _ ⟨g, hg, rfl⟩
        rw [← hcl]
        exact (ih _ (hfn g hg)).2 (by simpa only [hsn] using h g hg)
    rw [hmain]
    have hR : DP fun c : Fin 2 → V => φ.Realize Empty.elim
        (Fin.snoc (fun i => app (F i) (c 0)) (c 1) : Fin (m + 1) → V) := by
      refine ((DP.of_formula φ).subst (t := Fin.snoc (α := fun _ => (Fin 2 → V) → V)
        (fun i c => app (F i) (c 0)) fun c => c 1) fun i => ?_).congr fun c => ?_
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using DT.var _
        · simp only [Fin.snoc_castSucc]; prove_def
      · refine iff_of_eq (congrArg _ (funext fun i => ?_))
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hR' : ∀ {k : ℕ} {f g : (Fin k → V) → V}, DT f → DT g → DP fun c => φ.Realize Empty.elim
        (Fin.snoc (fun i => app (F i) (f c)) (g c) : Fin (m + 1) → V) := fun hf hg =>
      DP.comp₂ (P := fun s x => φ.Realize Empty.elim
        (Fin.snoc (fun i => app (F i) s) x : Fin (m + 1) → V)) hR hf hg
    constructor
    · intro h
      obtain ⟨g, hg, h1⟩ := exists_fn (R := fun s x => (∃ y, ¬ φ.Realize Empty.elim
          (Fin.snoc (fun i => app (F i) s) y : Fin (m + 1) → V)) → ¬ φ.Realize Empty.elim
          (Fin.snoc (fun i => app (F i) s) x : Fin (m + 1) → V)) S fun s _ => by
        by_cases h2 : ∃ y, ¬ φ.Realize Empty.elim
          (Fin.snoc (fun i => app (F i) s) y : Fin (m + 1) → V)
        · exact h2.imp fun _ hy _ => hy
        · exact ⟨∅, fun h => absurd h h2⟩
      refine hU.ae_mono (h g hg) (fun s hs h2 => ?_) (hR' (by prove_def) (by prove_def)) h3
      rw [BoundedFormula.realize_all]
      by_contra h4
      push Not at h4
      exact h1 s hs h4 h2
    · intro h g hg
      refine hU.ae_mono h (fun s _ h2 => ?_) h3 (hR' (by prove_def) (by prove_def))
      exact BoundedFormula.realize_all.1 h2 _

/-! ### The ultrapower embedding -/

omit hU in
/-- The function on `S` with constant value `x`. -/
noncomputable def constFn (S x : V) : V := lam S fun _ => x

omit hU in
@[defn] protected theorem DT.constFn {f₁ f₂ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) :
    DT fun c => constFn (f₁ c) (f₂ c) := by unfold constFn; prove_def

omit hU in
theorem isFn_constFn (S x : V) : IsFn (constFn S x) S := isFn_lam _

omit hU in
theorem app_constFn {x s : V} (hs : s ∈ S) : app (constFn S x) s = x := app_lam hs

/-- The map to the ultrapower is an elementary embedding of the universe. -/
theorem isEmbedding_ultrapower : IsEmbedding (fun x => cl U S (constFn S x)) (Ult U S) where
  def_j := dt_cl hU (by prove_def)
  def_M := by
    have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => cl U S (f c) := dt_cl hU
    unfold Ult; prove_def
  trans := by
    rintro _ y ⟨f, hf, rfl⟩ hy
    obtain ⟨g, hg, -, rfl⟩ := (mem_cl hU hf).1 hy
    exact ⟨g, hg, rfl⟩
  mem x := ⟨_, isFn_constFn S x, rfl⟩
  elem φ c := by
    have hdef : DP fun d : Fin 1 → V =>
        φ.Realize Empty.elim fun i => app (constFn S (c i)) (d 0) :=
      (DP.of_formula φ).subst (t := fun i d => app (constFn S (c i)) (d 0)) fun i => by prove_def
    rw [los hU φ _ fun i => isFn_constFn S (c i)]
    have h1 : ∀ s, s ∈ S → (fun i => app (constFn S (c i)) s) = c := fun s hs =>
      funext fun i => app_constFn hs
    constructor
    · intro h
      obtain ⟨s, hs, h2⟩ := hU.ae_exists h hdef
      rwa [h1 s hs] at h2
    · exact fun h => hU.ae_of_forall (fun s hs => by rwa [h1 s hs]) hdef

/-- Łoś's theorem for a statement that is given by one formula in all models. -/
theorem los_up [IsZF (classSub (Ult U S))] {m : ℕ} {P : ∀ A : ZModel.{u}, (Fin m → A) → Prop}
    (hP : UP P) (F : Fin m → V) (hF : ∀ i, IsFn (F i) S) :
    P ⟨classSub (Ult U S)⟩ (fun i => ⟨cl U S (F i), F i, hF i, rfl⟩) ↔
      AE U S fun s => P ⟨V⟩ fun i => app (F i) s := by
  obtain ⟨φ, hφ⟩ := hP
  rw [hφ, ← rC_iff]
  refine (los hU φ F hF).trans (iff_of_eq (congrArg _ (funext fun s => ?_)))
  exact propext (hφ ⟨V⟩ fun i => app (F i) s).symm

end SetModel
