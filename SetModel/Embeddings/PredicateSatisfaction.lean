module

public import SetModel.SetTheory.LargeCardinals
public import SetModel.SetTheory.ConstructibleCodes

/-!
# Satisfaction in a set with a predicate

`SatP M P c` is the set of the finite sequences of elements of `M` that satisfy the formula coded by
`c` in the structure `(M, ∈, P)`. The codes are those of `SetModel.SetTheory.Satisfaction`, and
`⟨4, i⟩` codes the formula `P(vᵢ)`.

* `mem_SatP_eq`, `mem_SatP_mem`, `mem_SatP_imp`, `mem_SatP_all`, `mem_SatP_pred`: the clauses.
* `sq_mem_SatP`: for the code of a formula of the language of set theory, this is truth in `(M, ∈)`.
* `IsElemSub X M`, `IsElemSubP X M P`: `X` is an elementary submodel of `(M, ∈)`, of `(M, ∈, P)`.
* `IsElemEmbP j M P N Q`: `j` is an elementary embedding of `(M, ∈, P)` in `(N, ∈, Q)`.
* `exists_code_sat`: every formula of the language of set theory is, as an internal code, a formula
  of the language with the predicate.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `s` satisfies the formula coded by `c` in `(M, ∈, P)`; `g` gives the assignments that satisfy
the parts of the formula. The code `⟨4, i⟩` stands for `P(vᵢ)`. -/
def SatStepP (M P c g s : V) : Prop :=
  SatStep M c g s ∨ ∃ i, c = opair (succ (succ (succ (succ ∅)))) i ∧ app s i ∈ P

@[defn] protected theorem DP.satStepP {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) :
    DP fun c => SatStepP (f c) (g c) (h c) (k c) (l c) := by unfold SatStepP; prove_def

/-- The set of the finite sequences of elements of `M` that satisfy the formula coded by `c` in
`(M, ∈, P)`. -/
noncomputable def SatP (M P c : V) : V := recT (fun c g => sep (FinSeq M) (SatStepP M P c g)) c

@[defn] protected theorem DT.satP {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => SatP (f c) (g c) (h c) := by unfold SetModel.SatP; prove_def

/-- `X` is an elementary submodel of `(M, ∈)`. -/
def IsElemSub (X M : V) : Prop :=
  X ⊆ M ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → (s ∈ Sat X c ↔ s ∈ Sat M c)

@[defn] protected theorem DP.isElemSub {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsElemSub (f c) (g c) := by unfold IsElemSub; prove_def

/-- `(X, ∈, X ∩ P)` is an elementary submodel of `(M, ∈, P)`. -/
def IsElemSubP (X M P : V) : Prop :=
  X ⊆ M ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq X → (s ∈ SatP X (X ∩ P) c ↔ s ∈ SatP M P c)

@[defn] protected theorem DP.isElemSubP {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsElemSubP (f c) (g c) (h c) := by unfold IsElemSubP; prove_def

/-- `j` is an elementary embedding of `(M, ∈, P)` in `(N, ∈, Q)`. -/
def IsElemEmbP (j M P N Q : V) : Prop :=
  IsFunc j M N ∧
    ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M → (s ∈ SatP M P c ↔ cmp j s ∈ SatP N Q c)

@[defn] protected theorem DP.isElemEmbP {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁)
    (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => IsElemEmbP (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold IsElemEmbP; prove_def

section Uniform

variable {f g h k l : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.cmp (hf : UT f) (hg : UT g) :
    UT fun A c => cmp (f A c) (g A c) := by unfold SetModel.cmp; prove_up

@[defnu] protected theorem UT.satP (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => SatP (f A c) (g A c) (h A c) := by
  unfold SetModel.SatP recT recU SatStepP SatStep; prove_up

@[defnu] protected theorem UP.isElemSub (hf : UT f) (hg : UT g) :
    UP fun A c => IsElemSub (f A c) (g A c) := by unfold IsElemSub; prove_up

@[defnu] protected theorem UP.isElemSubP (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => IsElemSubP (f A c) (g A c) (h A c) := by unfold IsElemSubP; prove_up

@[defnu] protected theorem UP.isElemEmbP (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k)
    (hl : UT l) : UP fun A c => IsElemEmbP (f A c) (g A c) (h A c) (k A c) (l A c) := by
  unfold IsElemEmbP IsFunc; prove_up

@[defnu] protected theorem UP.isElemEmb (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => IsElemEmb (f A c) (g A c) (h A c) := by unfold IsElemEmb IsFunc; prove_up

end Uniform

theorem SatP_subset (M P c : V) : SatP M P c ⊆ FinSeq M := fun s hs => by
  rw [SatP, recT_eq, mem_sep] at hs; exact hs.1

/-! ### The clauses -/

section Clauses

variable {M P s : V} (hs : s ∈ FinSeq M)

include hs

theorem mem_SatP {c : V} : s ∈ SatP M P c ↔ SatStepP M P c (lam (tc c) (SatP M P)) s := by
  rw [SatP, recT_eq, mem_sep, and_iff_right hs]; rfl

theorem mem_SatP_eq {i j : V} : s ∈ SatP M P (opair ∅ (opair i j)) ↔ app s i = app s j := by
  rw [mem_SatP hs, SatStepP, SatStep]
  simp only [opair_inj]
  constructor
  · rintro ((⟨a, b, ⟨-, rfl, rfl⟩, h⟩ | ⟨a, b, ⟨h, -⟩, -⟩ | ⟨a, b, ⟨h, -⟩, -⟩ | ⟨a, ⟨h, -⟩, -⟩) |
      ⟨a, ⟨h, -⟩, -⟩)
    · exact h
    all_goals exact (succ_ne_empty _ h.symm).elim
  · exact fun h => .inl (.inl ⟨i, j, ⟨trivial, rfl, rfl⟩, h⟩)

theorem mem_SatP_mem {i j : V} :
    s ∈ SatP M P (opair (succ ∅) (opair i j)) ↔ app s i ∈ app s j := by
  rw [mem_SatP hs, SatStepP, SatStep]
  simp only [opair_inj]
  constructor
  · rintro ((⟨a, b, ⟨h, -⟩, -⟩ | ⟨a, b, ⟨-, rfl, rfl⟩, h⟩ | ⟨a, b, ⟨h, -⟩, -⟩ | ⟨a, ⟨h, -⟩, -⟩) |
      ⟨a, ⟨h, -⟩, -⟩)
    · exact (succ_ne_empty _ h).elim
    · exact h
    all_goals exact (succ_ne_empty _ (succ_inj h).symm).elim
  · exact fun h => .inl (.inr (.inl ⟨i, j, ⟨trivial, rfl, rfl⟩, h⟩))

theorem mem_SatP_imp {a b : V} : s ∈ SatP M P (opair (succ (succ ∅)) (opair a b)) ↔
    (s ∈ SatP M P a → s ∈ SatP M P b) := by
  have h1 := app_lam (F := SatP M P) (mem_tc_opair_left (t := succ (succ ∅)) (a := a) (b := b))
  have h2 := app_lam (F := SatP M P) (mem_tc_opair_right (t := succ (succ ∅)) (a := a) (b := b))
  rw [mem_SatP hs, SatStepP, SatStep]
  constructor
  · rintro ((⟨a', b', h, -⟩ | ⟨a', b', h, -⟩ | ⟨a', b', h, h'⟩ | ⟨a', h, -⟩) | ⟨a', h, -⟩)
    · exact (succ_ne_empty _ (opair_inj.1 h).1).elim
    · exact (succ_ne_empty _ (succ_inj (opair_inj.1 h).1)).elim
    · obtain ⟨rfl, rfl⟩ := opair_inj.1 (opair_inj.1 h).2
      rwa [h1, h2] at h'
    · exact (succ_ne_empty _ (succ_inj (succ_inj (opair_inj.1 h).1)).symm).elim
    · exact (succ_ne_empty _ (succ_inj (succ_inj (opair_inj.1 h).1)).symm).elim
  · exact fun h => .inl (.inr (.inr (.inl ⟨a, b, rfl, by rwa [h1, h2]⟩)))

theorem mem_SatP_all {a : V} : s ∈ SatP M P (opair (succ (succ (succ ∅))) a) ↔
    ∀ x, x ∈ M → snoc s x ∈ SatP M P a := by
  have h1 := app_lam (F := SatP M P) (mem_tc_opair (t := succ (succ (succ ∅))) (a := a))
  rw [mem_SatP hs, SatStepP, SatStep]
  constructor
  · rintro ((⟨a', b', h, -⟩ | ⟨a', b', h, -⟩ | ⟨a', b', h, -⟩ | ⟨a', h, h'⟩) | ⟨a', h, -⟩)
    · exact (succ_ne_empty _ (opair_inj.1 h).1).elim
    · exact (succ_ne_empty _ (succ_inj (opair_inj.1 h).1)).elim
    · exact (succ_ne_empty _ (succ_inj (succ_inj (opair_inj.1 h).1))).elim
    · obtain ⟨-, rfl⟩ := opair_inj.1 h
      rwa [h1] at h'
    · exact (succ_ne_empty _ (succ_inj (succ_inj (succ_inj (opair_inj.1 h).1))).symm).elim
  · exact fun h => .inl (.inr (.inr (.inr ⟨a, rfl, by rwa [h1]⟩)))

theorem mem_SatP_pred {i : V} :
    s ∈ SatP M P (opair (succ (succ (succ (succ ∅)))) i) ↔ app s i ∈ P := by
  rw [mem_SatP hs, SatStepP, SatStep]
  constructor
  · rintro ((⟨a', b', h, -⟩ | ⟨a', b', h, -⟩ | ⟨a', b', h, -⟩ | ⟨a', h, -⟩) | ⟨a', h, h'⟩)
    · exact (succ_ne_empty _ (opair_inj.1 h).1).elim
    · exact (succ_ne_empty _ (succ_inj (opair_inj.1 h).1)).elim
    · exact (succ_ne_empty _ (succ_inj (succ_inj (opair_inj.1 h).1))).elim
    · exact (succ_ne_empty _ (succ_inj (succ_inj (succ_inj (opair_inj.1 h).1)))).elim
    · obtain ⟨-, rfl⟩ := opair_inj.1 h; exact h'
  · exact fun h => .inr ⟨i, rfl, h⟩

theorem not_mem_SatP_empty : s ∉ SatP M P ∅ := by
  have h0 : ∀ a b : V, (∅ : V) ≠ opair a b :=
    fun a b h => notMem_empty (upair a a) (h ▸ by simp [opair])
  rw [mem_SatP hs, SatStepP, SatStep]
  rintro ((⟨a, b, h, -⟩ | ⟨a, b, h, -⟩ | ⟨a, b, h, -⟩ | ⟨a, h, -⟩) | ⟨a, h, -⟩) <;> exact h0 _ _ h

end Clauses

/-- For the code of a formula of the language of set theory, satisfaction in `(M, ∈, P)` is truth in
`(M, ∈)`. -/
theorem sq_mem_SatP {M P : V} {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∀ {c : Fin n → V}, (∀ i, c i ∈ M) → (sq c ∈ SatP M P (SetModel.code φ) ↔ RIn M φ c) := by
  induction φ with
  | falsum => exact fun h => iff_of_false (not_mem_SatP_empty (sq_mem_FinSeq h)) id
  | equal s t =>
    intro c h
    rw [SetModel.code, mem_SatP_eq (sq_mem_FinSeq h), app_sq_codeT h, app_sq_codeT h]; rfl
  | rel r ts =>
    intro c h
    cases r
    change sq c ∈ SatP M P (opair (succ ∅) (opair (codeT (ts 0)) (codeT (ts 1)))) ↔ _
    rw [mem_SatP_mem (sq_mem_FinSeq h), app_sq_codeT h, app_sq_codeT h]; rfl
  | imp φ ψ ih₁ ih₂ =>
    intro c h
    rw [SetModel.code, mem_SatP_imp (sq_mem_FinSeq h), ih₁ h, ih₂ h]; rfl
  | all φ ih =>
    intro c h
    rw [SetModel.code, mem_SatP_all (sq_mem_FinSeq h)]
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    rw [← ih fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hx
      · simpa using h i]
    simp [SetModel.sq]

/-! ### Formulas without the predicate -/

/-- The codes are closed under the operations that build formulas. -/
theorem num_opair_mem_Vs {x : V} (k : ℕ) (hx : x ∈ Vs (omega : V)) :
    opair (num k) x ∈ Vs (omega : V) :=
  opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega (num_mem_omega k)) hx

/-- For every internal formula `c` of the language of set theory there is an internal formula of the
language with the predicate that has the same meaning in all structures. -/
theorem exists_code_sat (c : V) : ∃ c', (c ∈ Vs (omega : V) → c' ∈ Vs (omega : V)) ∧
    ∀ M P s, s ∈ FinSeq M → (s ∈ SatP M P c' ↔ s ∈ Sat M c) := by
  refine tc_induction (P := fun c => ∃ c', (c ∈ Vs (omega : V) → c' ∈ Vs (omega : V)) ∧
    ∀ M P s, s ∈ FinSeq M → (s ∈ SatP M P c' ↔ s ∈ Sat M c)) (fun c ih => ?_) c
  have ht := isTrans_Vs (isOrd_omega (V := V))
  have hm : ∀ {x y : V}, opair x y ∈ Vs (omega : V) → y ∈ Vs (omega : V) := fun {x y} h =>
    ht _ (ht _ h (upair x y) (by simp [opair])) _ (by simp)
  have hm' : ∀ {x y : V}, opair x y ∈ Vs (omega : V) → x ∈ Vs (omega : V) := fun {x y} h =>
    ht _ (ht _ h (upair x y) (by simp [opair])) _ (by simp)
  by_cases h1 : ∃ i j, c = opair ∅ (opair i j)
  · obtain ⟨i, j, rfl⟩ := h1
    exact ⟨_, id, fun M P s hs => by rw [mem_SatP_eq hs, mem_Sat_eq hs]⟩
  by_cases h2 : ∃ i j, c = opair (succ ∅) (opair i j)
  · obtain ⟨i, j, rfl⟩ := h2
    exact ⟨_, id, fun M P s hs => by rw [mem_SatP_mem hs, mem_Sat_mem hs]⟩
  by_cases h3 : ∃ a b, c = opair (succ (succ ∅)) (opair a b)
  · obtain ⟨a, b, rfl⟩ := h3
    obtain ⟨a', ha, ha'⟩ := ih a mem_tc_opair_left
    obtain ⟨b', hb, hb'⟩ := ih b mem_tc_opair_right
    refine ⟨opair (succ (succ ∅)) (opair a' b'), fun h => num_opair_mem_Vs 2
      (opair_mem_Vs isLim_omega (ha (hm' (hm h))) (hb (hm (hm h)))), fun M P s hs => ?_⟩
    rw [mem_SatP_imp hs, mem_Sat_imp hs, ha' M P s hs, hb' M P s hs]
  by_cases h4 : ∃ a, c = opair (succ (succ (succ ∅))) a
  · obtain ⟨a, rfl⟩ := h4
    obtain ⟨a', ha, ha'⟩ := ih a mem_tc_opair
    refine ⟨opair (succ (succ (succ ∅))) a', fun h => num_opair_mem_Vs 3 (ha (hm h)),
      fun M P s hs => ?_⟩
    rw [mem_SatP_all hs, mem_Sat_all hs]
    exact forall_congr' fun x => forall_congr' fun hx => ha' M P _ (snoc_mem_FinSeq hs hx)
  · refine ⟨∅, fun _ => ord_mem_Vs isLim_omega empty_mem_omega, fun M P s hs =>
      iff_of_false (not_mem_SatP_empty hs) fun h => ?_⟩
    rw [Sat, recT_eq, mem_sep] at h
    rcases h.2 with ⟨i, j, h, -⟩ | ⟨i, j, h, -⟩ | ⟨a, b, h, -⟩ | ⟨a, h, -⟩
    · exact h1 ⟨i, j, h⟩
    · exact h2 ⟨i, j, h⟩
    · exact h3 ⟨a, b, h⟩
    · exact h4 ⟨a, h⟩

/-- For every internal formula `c` of the language with the predicate there is an internal formula
of the language of set theory that has the same meaning in the structures with the empty predicate.
-/
theorem exists_code_satP (c : V) : ∃ c', (c ∈ Vs (omega : V) → c' ∈ Vs (omega : V)) ∧
    ∀ M s, s ∈ FinSeq M → (s ∈ Sat M c' ↔ s ∈ SatP M ∅ c) := by
  refine tc_induction (P := fun c => ∃ c', (c ∈ Vs (omega : V) → c' ∈ Vs (omega : V)) ∧
    ∀ M s, s ∈ FinSeq M → (s ∈ Sat M c' ↔ s ∈ SatP M ∅ c)) (fun c ih => ?_) c
  have ht := isTrans_Vs (isOrd_omega (V := V))
  have hm : ∀ {x y : V}, opair x y ∈ Vs (omega : V) → y ∈ Vs (omega : V) := fun {x y} h =>
    ht _ (ht _ h (upair x y) (by simp [opair])) _ (by simp)
  have hm' : ∀ {x y : V}, opair x y ∈ Vs (omega : V) → x ∈ Vs (omega : V) := fun {x y} h =>
    ht _ (ht _ h (upair x y) (by simp [opair])) _ (by simp)
  by_cases h1 : ∃ i j, c = opair ∅ (opair i j)
  · obtain ⟨i, j, rfl⟩ := h1
    exact ⟨_, id, fun M s hs => by rw [mem_SatP_eq hs, mem_Sat_eq hs]⟩
  by_cases h2 : ∃ i j, c = opair (succ ∅) (opair i j)
  · obtain ⟨i, j, rfl⟩ := h2
    exact ⟨_, id, fun M s hs => by rw [mem_SatP_mem hs, mem_Sat_mem hs]⟩
  by_cases h3 : ∃ a b, c = opair (succ (succ ∅)) (opair a b)
  · obtain ⟨a, b, rfl⟩ := h3
    obtain ⟨a', ha, ha'⟩ := ih a mem_tc_opair_left
    obtain ⟨b', hb, hb'⟩ := ih b mem_tc_opair_right
    refine ⟨opair (succ (succ ∅)) (opair a' b'), fun h => num_opair_mem_Vs 2
      (opair_mem_Vs isLim_omega (ha (hm' (hm h))) (hb (hm (hm h)))), fun M s hs => ?_⟩
    rw [mem_SatP_imp hs, mem_Sat_imp hs, ha' M s hs, hb' M s hs]
  by_cases h4 : ∃ a, c = opair (succ (succ (succ ∅))) a
  · obtain ⟨a, rfl⟩ := h4
    obtain ⟨a', ha, ha'⟩ := ih a mem_tc_opair
    refine ⟨opair (succ (succ (succ ∅))) a', fun h => num_opair_mem_Vs 3 (ha (hm h)),
      fun M s hs => ?_⟩
    rw [mem_SatP_all hs, mem_Sat_all hs]
    exact forall_congr' fun x => forall_congr' fun hx => ha' M _ (snoc_mem_FinSeq hs hx)
  · refine ⟨∅, fun _ => ord_mem_Vs isLim_omega empty_mem_omega, fun M s hs =>
      iff_of_false (not_mem_Sat_empty hs) fun h => ?_⟩
    rcases (mem_SatP hs).1 h with (⟨i, j, h, -⟩ | ⟨i, j, h, -⟩ | ⟨a, b, h, -⟩ | ⟨a, h, -⟩) |
      ⟨i, -, h⟩
    · exact h1 ⟨i, j, h⟩
    · exact h2 ⟨i, j, h⟩
    · exact h3 ⟨a, b, h⟩
    · exact h4 ⟨a, h⟩
    · exact notMem_empty _ h

theorem isFunc_cmp {j M N s k : V} (hj : IsFunc j M N) (hs : IsFunc s k M) :
    IsFunc (cmp j s) k N := by
  rw [SetModel.cmp, hs.dom_eq]
  exact (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hj.app_mem (hs.app_mem hi)

theorem app_cmp {j M s k i : V} (hs : IsFunc s k M) (hi : i ∈ k) :
    app (cmp j s) i = app j (app s i) := by
  rw [SetModel.cmp, hs.dom_eq, app_lam hi]

theorem cmp_mem_FinSeq {j M N s : V} (hj : IsFunc j M N) (hs : s ∈ FinSeq M) :
    cmp j s ∈ FinSeq N := by
  obtain ⟨k, hk, h⟩ := mem_FinSeq.1 hs
  exact mem_FinSeq.2 ⟨k, hk, isFunc_cmp hj h⟩

/-- An elementary submodel of a structure with a predicate is an elementary submodel of its reduct
to the language of set theory. -/
theorem IsElemSubP.isElemSub {X M P : V} (h : IsElemSubP X M P) : IsElemSub X M := by
  refine ⟨h.1, fun c hc s hs => ?_⟩
  obtain ⟨c', h1, h2⟩ := exists_code_sat c
  have hs' : s ∈ FinSeq M := by
    obtain ⟨k, hk, hf⟩ := mem_FinSeq.1 hs
    exact mem_FinSeq.2 ⟨k, hk, hf.isFn.isFunc fun a ha => h.1 _ (hf.app_mem ha)⟩
  rw [← h2 X (X ∩ P) s hs, ← h2 M P s hs', h.2 c' (h1 hc) s hs]

/-- An elementary embedding of structures with a predicate is an elementary embedding of their
reducts to the language of set theory. -/
theorem IsElemEmbP.isElemEmb {j M P N Q : V} (h : IsElemEmbP j M P N Q) : IsElemEmb j M N := by
  refine ⟨h.1, fun c hc s hs => ?_⟩
  obtain ⟨c', h1, h2⟩ := exists_code_sat c
  rw [← h2 M P s hs, ← h2 N Q _ (cmp_mem_FinSeq h.1 hs), h.2 c' (h1 hc) s hs]

/-- Elementary submodels for the language of set theory are elementary submodels for the empty
predicate. -/
theorem IsElemSub.isElemSubP_empty {X M : V} (h : IsElemSub X M) : IsElemSubP X M ∅ := by
  refine ⟨h.1, fun c hc s hs => ?_⟩
  obtain ⟨c', h1, h2⟩ := exists_code_satP c
  have hs' : s ∈ FinSeq M := by
    obtain ⟨k, hk, hf⟩ := mem_FinSeq.1 hs
    exact mem_FinSeq.2 ⟨k, hk, hf.isFn.isFunc fun a ha => h.1 _ (hf.app_mem ha)⟩
  rw [show X ∩ ∅ = (∅ : V) from ext fun z => by simp, ← h2 X s hs, ← h2 M s hs',
    h.2 c' (h1 hc) s hs]

/-- Elementary embeddings for the language of set theory are elementary embeddings for the empty
predicate. -/
theorem IsElemEmb.isElemEmbP_empty {j M N : V} (h : IsElemEmb j M N) :
    IsElemEmbP j M ∅ N ∅ := by
  refine ⟨h.1, fun c hc s hs => ?_⟩
  obtain ⟨c', h1, h2⟩ := exists_code_satP c
  rw [← h2 M s hs, ← h2 N _ (cmp_mem_FinSeq h.1 hs), h.2 c' (h1 hc) s hs]

/-! ### The predicate as an element -/

section Pred

variable {X M P : V}

/-- `v₁ ∈ v₀ → P(v₁)` for all `v₁`. -/
theorem sat_sub {z : V} (hz : z ∈ M) : snoc ∅ z ∈ SatP M P (opair (num 3) (opair (num 2)
    (opair (opair (num 1) (opair (num 1) ∅)) (opair (num 4) (num 1))))) ↔
    ∀ w, w ∈ M → w ∈ z → w ∈ P := by
  have h0 : IsFunc (∅ : V) ∅ M := ⟨fun _ h => (notMem_empty _ h).elim,
    fun _ h => (notMem_empty _ h).elim⟩
  have h1 := snoc_mem_FinSeq (empty_mem_FinSeq M) hz
  have h2 : IsFunc (snoc ∅ z) (succ ∅) M := isFunc_snoc h0 hz
  refine (mem_SatP_all h1).trans (forall_congr' fun w => forall_congr' fun hw => ?_)
  have h3 := snoc_mem_FinSeq h1 hw
  refine (mem_SatP_imp h3).trans (imp_congr ((mem_SatP_mem h3).trans ?_)
    ((mem_SatP_pred h3).trans ?_))
  · change app _ (succ ∅) ∈ app _ ∅ ↔ _
    rw [app_snoc_last h2 hw, app_snoc_of_mem h2 hw (by simp), app_snoc_last h0 hz]
  · change app _ (succ ∅) ∈ P ↔ _
    rw [app_snoc_last h2 hw]

/-- `P(v₁) → v₁ ∈ v₀` for all `v₁`. -/
theorem sat_sup {z : V} (hz : z ∈ M) : snoc ∅ z ∈ SatP M P (opair (num 3) (opair (num 2)
    (opair (opair (num 4) (num 1)) (opair (num 1) (opair (num 1) ∅))))) ↔
    ∀ w, w ∈ M → w ∈ P → w ∈ z := by
  have h0 : IsFunc (∅ : V) ∅ M := ⟨fun _ h => (notMem_empty _ h).elim,
    fun _ h => (notMem_empty _ h).elim⟩
  have h1 := snoc_mem_FinSeq (empty_mem_FinSeq M) hz
  have h2 : IsFunc (snoc ∅ z) (succ ∅) M := isFunc_snoc h0 hz
  refine (mem_SatP_all h1).trans (forall_congr' fun w => forall_congr' fun hw => ?_)
  have h3 := snoc_mem_FinSeq h1 hw
  refine (mem_SatP_imp h3).trans (imp_congr ((mem_SatP_pred h3).trans ?_)
    ((mem_SatP_mem h3).trans ?_))
  · change app _ (succ ∅) ∈ P ↔ _
    rw [app_snoc_last h2 hw]
  · change app _ (succ ∅) ∈ app _ ∅ ↔ _
    rw [app_snoc_last h2 hw, app_snoc_of_mem h2 hw (by simp), app_snoc_last h0 hz]

theorem codes_mem_Vs : (opair (num 3) (opair (num 2)
      (opair (opair (num 1) (opair (num 1) ∅)) (opair (num 4) (num 1)))) : V) ∈ Vs (omega : V) ∧
    (opair (num 3) (opair (num 2)
      (opair (opair (num 4) (num 1)) (opair (num 1) (opair (num 1) ∅)))) : V) ∈ Vs (omega : V) := by
  have h0 : ∀ k : ℕ, (num k : V) ∈ Vs omega := fun k => ord_mem_Vs isLim_omega (num_mem_omega k)
  have hp : ∀ {x y : V}, x ∈ Vs omega → y ∈ Vs omega → opair x y ∈ Vs omega :=
    opair_mem_Vs isLim_omega
  exact ⟨hp (h0 3) (hp (h0 2) (hp (hp (h0 1) (hp (h0 1) (h0 0))) (hp (h0 4) (h0 1)))),
    hp (h0 3) (hp (h0 2) (hp (hp (h0 4) (h0 1)) (hp (h0 1) (hp (h0 1) (h0 0)))))⟩

/-- If the predicate of a transitive structure is one of its elements, then it belongs to every
elementary submodel. -/
theorem IsElemSubP.pred_mem (h : IsElemSubP X M P) (hM : IsTrans M) (hP : P ∈ M) : P ∈ X := by
  obtain ⟨hA, hB⟩ := codes_mem_Vs (V := V)
  set A : V := opair (num 3) (opair (num 2)
    (opair (opair (num 1) (opair (num 1) ∅)) (opair (num 4) (num 1)))) with hAd
  set B : V := opair (num 3) (opair (num 2)
    (opair (opair (num 4) (num 1)) (opair (num 1) (opair (num 1) ∅)))) with hBd
  have hp : ∀ {x y : V}, x ∈ Vs omega → y ∈ Vs omega → opair x y ∈ Vs omega :=
    opair_mem_Vs isLim_omega
  have h0 : ∀ k : ℕ, (num k : V) ∈ Vs omega := fun k => ord_mem_Vs isLim_omega (num_mem_omega k)
  -- the formula `∀ z, ¬ z = P`
  have hc : opair (num 3) (opair (num 2) (opair A (opair (num 2) (opair B ∅)))) ∈ Vs (omega : V) :=
    hp (h0 3) (hp (h0 2) (hp hA (hp (h0 2) (hp hB (h0 0)))))
  have key : ∀ N Q : V, ∅ ∈ SatP N Q (opair (num 3) (opair (num 2) (opair A (opair (num 2)
      (opair B ∅))))) ↔ ∀ z, z ∈ N → snoc ∅ z ∈ SatP N Q A → ¬ snoc ∅ z ∈ SatP N Q B :=
    fun N Q => by
      refine (mem_SatP_all (empty_mem_FinSeq N)).trans
        (forall_congr' fun z => forall_congr' fun hz => ?_)
      have h1 := snoc_mem_FinSeq (empty_mem_FinSeq N) hz
      refine (mem_SatP_imp h1).trans (imp_congr_right fun _ => (mem_SatP_imp h1).trans ?_)
      exact ⟨fun h h' => not_mem_SatP_empty h1 (h h'), fun h h' => (h h').elim⟩
  have h1 := (h.2 _ hc ∅ (empty_mem_FinSeq X)).not
  rw [key, key] at h1
  have h2 := h1.2 fun h2 => h2 P hP ((sat_sub hP).2 fun _ _ => id) ((sat_sup hP).2 fun _ _ => id)
  push Not at h2
  obtain ⟨z, hz, h3, h4⟩ := h2
  have hzs := snoc_mem_FinSeq (empty_mem_FinSeq X) hz
  have h5 := (sat_sub (h.1 z hz)).1 ((h.2 _ hA _ hzs).1 h3)
  have h6 := (sat_sup (h.1 z hz)).1 ((h.2 _ hB _ hzs).1 h4)
  rwa [show P = z from ext fun w => ⟨fun hw => h6 w (hM _ hP _ hw) hw,
    fun hw => h5 w (hM _ (h.1 z hz) _ hw) hw⟩]

/-- An elementary embedding fixes the predicate, if the predicate is an element of the domain. -/
theorem IsElemEmbP.app_pred {j : V} (h : IsElemEmbP j X (X ∩ P) M P) (hM : IsTrans M)
    (hPX : P ∈ X) (hP : P ⊆ M) : app j P = P := by
  obtain ⟨hA, hB⟩ := codes_mem_Vs (V := V)
  have hs := snoc_mem_FinSeq (empty_mem_FinSeq X) hPX
  have hjP := h.1.app_mem hPX
  have h0 : IsFunc (∅ : V) ∅ X := ⟨fun _ h => (notMem_empty _ h).elim,
    fun _ h => (notMem_empty _ h).elim⟩
  have h1 : cmp j (snoc ∅ P) = snoc ∅ (app j P) := by
    have h0' : IsFunc (∅ : V) ∅ M := ⟨fun _ h => (notMem_empty _ h).elim,
      fun _ h => (notMem_empty _ h).elim⟩
    refine (isFunc_cmp h.1 (isFunc_snoc h0 hPX)).ext (isFunc_snoc h0' hjP) fun i hi => ?_
    rw [app_cmp (isFunc_snoc h0 hPX) hi]
    obtain rfl : i = ∅ := by simpa using hi
    rw [app_snoc_last h0 hPX, app_snoc_last h0' hjP]
  have h2 := (h.2 _ hA _ hs).1 ((sat_sub hPX).2 fun w hw hwP => mem_inter.2 ⟨hw, hwP⟩)
  have h3 := (h.2 _ hB _ hs).1 ((sat_sup hPX).2 fun w _ hwP => (mem_inter.1 hwP).2)
  rw [h1] at h2 h3
  exact ext fun w => ⟨fun hw => (sat_sub hjP).1 h2 w (hM _ hjP _ hw) hw,
    fun hw => (sat_sup hjP).1 h3 w (hP w hw) hw⟩

end Pred

end Defs

end SetModel
