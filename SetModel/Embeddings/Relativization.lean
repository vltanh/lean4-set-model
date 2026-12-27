module

public import SetModel.Embeddings.ElementaryMaps

/-!
# Parameters for predicates and bounds

Let `X` be an elementary submodel of `M` and let `j : X → N` be an elementary embedding, where the
sets `X`, `M`, `N` need not be models of any set theory. This file translates the internal formulas.

* `exists_code_param`: a formula with the predicate `P(v)` becomes a formula with the parameter `y`,
  where `P(v)` stands for `v ∈ y`. So `X` is an elementary submodel of `(M, y)` if `y ∈ X`
  (`IsElemSub.isElemSubP`), and `j` is elementary for the predicate `y` if `j(y) = y`
  (`IsElemEmb.isElemEmbP`).
* `exists_code_bound`: a formula becomes a formula with the parameter `a` whose quantifiers are
  restricted to `a`. So `X ∩ a` is an elementary submodel of `a` if `a ∈ X`
  (`IsElemSubP.inter`), and the restriction of `j` to `X ∩ a` is an elementary embedding in `a` if
  `j(a) = a` (`IsElemEmbP.restrict`).
* `IsElemSub.Vs_mem`: an elementary submodel of `V_{α+1}` has `V_α` as an element, and the
  elementary embeddings of it in `V_{α+1}` fix `V_α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-! ### Sequences with a parameter in front -/

/-- `t` is the sequence `s` of length `n` with `y` in front. -/
def IsPrepend (t y s n : V) : Prop :=
  app t ∅ = y ∧ ∀ i, i ∈ n → app t (succ i) = app s i

@[defn] protected theorem DP.isPrepend {m : ℕ} {f g h k : (Fin m → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => IsPrepend (f c) (g c) (h c) (k c) := by
  unfold IsPrepend; prove_def

theorem isFunc_empty (M : V) : IsFunc (∅ : V) ∅ M :=
  ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩

theorem app_eq_empty {F x : V} (h : x ∉ dom F) : app F x = ∅ := eq_empty_iff.2 fun z hz => by
  obtain ⟨y, hy, -⟩ := mem_app.1 hz
  exact h (mem_dom.2 ⟨y, hy⟩)

theorem empty_mem_succ_of_mem_omega {n : V} (hn : n ∈ (omega : V)) : ∅ ∈ succ n :=
  isOrd_empty.mem_of_subset_of_mem (isOrd_of_mem_omega hn).succ
    (fun z hz => (notMem_empty z hz).elim) (mem_succ.2 (.inr rfl))

theorem succ_mem_succ_of_mem_nat {n i : V} (hn : n ∈ (omega : V)) (hi : i ∈ n) :
    succ i ∈ succ n := by
  have hO := isOrd_of_mem_omega hn
  rcases (hO.mem hi).succ.trichotomy hO with h | h | h
  · exact mem_succ.2 (.inl h)
  · exact mem_succ.2 (.inr h)
  · rcases mem_succ.1 h with h | h
    · exact (mem_irrefl _ (hO.trans h hi)).elim
    · exact (mem_irrefl _ (h ▸ hi)).elim

theorem IsPrepend.snoc {t y s n M x : V} (h : IsPrepend t y s n) (hn : n ∈ (omega : V))
    (hs : IsFunc s n M) (ht : IsFunc t (succ n) M) (hx : x ∈ M) :
    IsPrepend (SetModel.snoc t x) y (SetModel.snoc s x) (succ n) := by
  refine ⟨(app_snoc_of_mem ht hx (empty_mem_succ_of_mem_omega hn)).trans h.1, fun i hi => ?_⟩
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc_of_mem ht hx (succ_mem_succ_of_mem_nat hn hi), app_snoc_of_mem hs hx hi, h.2 i hi]
  · rw [app_snoc_last ht hx, app_snoc_last hs hx]

theorem exists_prepend {M y s n : V} (hs : s ∈ FinSeq M) (hf : IsFunc s n M) (hy : y ∈ M) :
    n ∈ (omega : V) ∧ ∃ t, IsFunc t (succ n) M ∧ IsPrepend t y s n := by
  obtain ⟨k, hk, hk', t, h1, h2⟩ : ∃ k, k ∈ (omega : V) ∧ IsFunc s k M ∧
      ∃ t, IsFunc t (succ k) M ∧ IsPrepend t y s k := by
    refine FinSeq_induction (M := M) (Q := fun s => ∃ k, k ∈ (omega : V) ∧ IsFunc s k M ∧
      ∃ t, IsFunc t (succ k) M ∧ IsPrepend t y s k) ?_ (fun s x hx ih => ?_) hs
    · exact ⟨∅, empty_mem_omega, isFunc_empty M, _, isFunc_snoc (isFunc_empty M) hy,
        app_snoc_last (isFunc_empty M) hy, fun i hi => (notMem_empty i hi).elim⟩
    · obtain ⟨k, hk, hs, t, ht, h⟩ := ih
      exact ⟨_, succ_mem_omega hk, isFunc_snoc hs hx, _, isFunc_snoc ht hx, h.snoc hk hs ht hx⟩
  obtain rfl : k = n := hk'.dom_eq.symm.trans hf.dom_eq
  exact ⟨hk, t, h1, h2⟩

/-- For every variable there is a variable that has, after a parameter is put in front, the value
that the first one had. -/
theorem exists_index (i : V) : ∃ i', (i ∈ Vs (omega : V) → i' ∈ Vs (omega : V)) ∧
    ∀ M y s t n, n ∈ (omega : V) → IsFunc s n M → IsFunc t (succ n) M → IsPrepend t y s n →
      app t i' = app s i := by
  by_cases hi : i ∈ (omega : V)
  · refine ⟨succ i, fun _ => ord_mem_Vs isLim_omega (succ_mem_omega hi),
      fun M y s t n hn hs ht h => ?_⟩
    by_cases hin : i ∈ n
    · exact h.2 i hin
    · rw [app_eq_empty (F := s) (by rwa [hs.dom_eq]), app_eq_empty (F := t)]
      rw [ht.dom_eq]
      intro h'
      rcases mem_succ.1 h' with h' | h'
      · exact hin ((isOrd_of_mem_omega hn).trans (mem_succ.2 (.inr rfl)) h')
      · exact hin (h' ▸ mem_succ.2 (.inr rfl))
  · refine ⟨i, id, fun M y s t n hn hs ht h => ?_⟩
    rw [app_eq_empty (F := t), app_eq_empty (F := s)]
    · exact fun h' => hi (isOrd_omega.1 _ hn _ (hs.dom_eq ▸ h'))
    · exact fun h' => hi (isOrd_omega.1 _ (succ_mem_omega hn) _ (ht.dom_eq ▸ h'))

theorem app_mem_of_empty_mem {M s n i : V} (hs : IsFunc s n M) (h0 : ∅ ∈ M) : app s i ∈ M := by
  by_cases hi : i ∈ n
  · exact hs.app_mem hi
  · rwa [app_eq_empty (by rwa [hs.dom_eq])]

theorem of_opair_mem_Vs {x y : V} (h : opair x y ∈ Vs (omega : V)) :
    x ∈ Vs (omega : V) ∧ y ∈ Vs (omega : V) := by
  have ht := isTrans_Vs (isOrd_omega (V := V))
  have h1 := ht _ h (upair x y) (by simp [opair])
  exact ⟨ht _ h1 _ (by simp), ht _ h1 _ (by simp)⟩

theorem not_mem_SatP_of_ne {M P c s : V} (hs : s ∈ FinSeq M)
    (h1 : ¬ ∃ i j, c = opair ∅ (opair i j)) (h2 : ¬ ∃ i j, c = opair (succ ∅) (opair i j))
    (h3 : ¬ ∃ a b, c = opair (succ (succ ∅)) (opair a b))
    (h4 : ¬ ∃ a, c = opair (succ (succ (succ ∅))) a)
    (h5 : ¬ ∃ i, c = opair (succ (succ (succ (succ ∅)))) i) : s ∉ SatP M P c := fun h => by
  rcases (mem_SatP hs).1 h with (⟨i, j, h, -⟩ | ⟨i, j, h, -⟩ | ⟨a, b, h, -⟩ | ⟨a, h, -⟩) |
    ⟨i, h, -⟩
  · exact h1 ⟨i, j, h⟩
  · exact h2 ⟨i, j, h⟩
  · exact h3 ⟨a, b, h⟩
  · exact h4 ⟨a, h⟩
  · exact h5 ⟨i, h⟩

/-! ### The translations -/

/-- For every internal formula `c` with the predicate there is an internal formula `c'` of the
language of set theory that says, with the parameter `y` in front, what `c` says for the predicate
`y`. -/
theorem exists_code_param (c : V) : ∃ c', (c ∈ Vs (omega : V) → c' ∈ Vs (omega : V)) ∧
    ∀ M y s t n, n ∈ (omega : V) → ∅ ∈ M → IsFunc s n M → IsFunc t (succ n) M →
      IsPrepend t y s n → (t ∈ Sat M c' ↔ s ∈ SatP M (M ∩ y) c) := by
  refine tc_induction (P := fun c => ∃ c', (c ∈ Vs (omega : V) → c' ∈ Vs (omega : V)) ∧
    ∀ M y s t n, n ∈ (omega : V) → ∅ ∈ M → IsFunc s n M → IsFunc t (succ n) M →
      IsPrepend t y s n → (t ∈ Sat M c' ↔ s ∈ SatP M (M ∩ y) c)) (fun c ih => ?_) c
  have hF : ∀ {M s n : V}, n ∈ (omega : V) → IsFunc s n M → s ∈ FinSeq M :=
    fun hn hs => mem_FinSeq.2 ⟨_, hn, hs⟩
  by_cases h1 : ∃ i j, c = opair ∅ (opair i j)
  · obtain ⟨i, j, rfl⟩ := h1
    obtain ⟨i', hi, hi'⟩ := exists_index i
    obtain ⟨j', hj, hj'⟩ := exists_index j
    refine ⟨opair ∅ (opair i' j'), fun h => ?_, fun M y s t n hn h0 hs ht h => ?_⟩
    · have h' := of_opair_mem_Vs (of_opair_mem_Vs h).2
      exact num_opair_mem_Vs 0 (opair_mem_Vs isLim_omega (hi h'.1) (hj h'.2))
    · rw [mem_Sat_eq (hF (succ_mem_omega hn) ht), mem_SatP_eq (hF hn hs),
        hi' M y s t n hn hs ht h, hj' M y s t n hn hs ht h]
  by_cases h2 : ∃ i j, c = opair (succ ∅) (opair i j)
  · obtain ⟨i, j, rfl⟩ := h2
    obtain ⟨i', hi, hi'⟩ := exists_index i
    obtain ⟨j', hj, hj'⟩ := exists_index j
    refine ⟨opair (succ ∅) (opair i' j'), fun h => ?_, fun M y s t n hn h0 hs ht h => ?_⟩
    · have h' := of_opair_mem_Vs (of_opair_mem_Vs h).2
      exact num_opair_mem_Vs 1 (opair_mem_Vs isLim_omega (hi h'.1) (hj h'.2))
    · rw [mem_Sat_mem (hF (succ_mem_omega hn) ht), mem_SatP_mem (hF hn hs),
        hi' M y s t n hn hs ht h, hj' M y s t n hn hs ht h]
  by_cases h3 : ∃ a b, c = opair (succ (succ ∅)) (opair a b)
  · obtain ⟨a, b, rfl⟩ := h3
    obtain ⟨a', ha, ha'⟩ := ih a mem_tc_opair_left
    obtain ⟨b', hb, hb'⟩ := ih b mem_tc_opair_right
    refine ⟨opair (succ (succ ∅)) (opair a' b'), fun h => ?_, fun M y s t n hn h0 hs ht h => ?_⟩
    · have h' := of_opair_mem_Vs (of_opair_mem_Vs h).2
      exact num_opair_mem_Vs 2 (opair_mem_Vs isLim_omega (ha h'.1) (hb h'.2))
    · rw [mem_Sat_imp (hF (succ_mem_omega hn) ht), mem_SatP_imp (hF hn hs),
        ha' M y s t n hn h0 hs ht h, hb' M y s t n hn h0 hs ht h]
  by_cases h4 : ∃ a, c = opair (succ (succ (succ ∅))) a
  · obtain ⟨a, rfl⟩ := h4
    obtain ⟨a', ha, ha'⟩ := ih a mem_tc_opair
    refine ⟨opair (succ (succ (succ ∅))) a', fun h => num_opair_mem_Vs 3 (ha (of_opair_mem_Vs h).2),
      fun M y s t n hn h0 hs ht h => ?_⟩
    rw [mem_Sat_all (hF (succ_mem_omega hn) ht), mem_SatP_all (hF hn hs)]
    exact forall_congr' fun x => forall_congr' fun hx => ha' M y _ _ _ (succ_mem_omega hn) h0
      (isFunc_snoc hs hx) (isFunc_snoc ht hx) (h.snoc hn hs ht hx)
  by_cases h5 : ∃ i, c = opair (succ (succ (succ (succ ∅)))) i
  · obtain ⟨i, rfl⟩ := h5
    obtain ⟨i', hi, hi'⟩ := exists_index i
    refine ⟨opair (succ ∅) (opair i' ∅), fun h => num_opair_mem_Vs 1 (opair_mem_Vs isLim_omega
      (hi (of_opair_mem_Vs h).2) (ord_mem_Vs isLim_omega empty_mem_omega)),
      fun M y s t n hn h0 hs ht h => ?_⟩
    rw [mem_Sat_mem (hF (succ_mem_omega hn) ht), mem_SatP_pred (hF hn hs),
      hi' M y s t n hn hs ht h, h.1, mem_inter, and_iff_right (app_mem_of_empty_mem hs h0)]
  · exact ⟨∅, fun _ => ord_mem_Vs isLim_omega empty_mem_omega, fun M y s t n hn h0 hs ht h =>
      iff_of_false (not_mem_Sat_empty (hF (succ_mem_omega hn) ht))
        (not_mem_SatP_of_ne (hF hn hs) h1 h2 h3 h4 h5)⟩

/-- For every internal formula `c` with the predicate, and for the sequences of length `n`, there is
an internal formula `c'` that says, with the parameter `a` in front, what `c` says in the trace of
the structure on `a`. -/
theorem exists_code_bound (c : V) : ∀ n, n ∈ (omega : V) →
    ∃ c', (c ∈ Vs (omega : V) → c' ∈ Vs (omega : V)) ∧
      ∀ M P a s t, ∅ ∈ M ∩ a → IsFunc s n (M ∩ a) → IsFunc t (succ n) M → IsPrepend t a s n →
        (t ∈ SatP M P c' ↔ s ∈ SatP (M ∩ a) (M ∩ a ∩ P) c) := by
  refine tc_induction (P := fun c => ∀ n, n ∈ (omega : V) →
    ∃ c', (c ∈ Vs (omega : V) → c' ∈ Vs (omega : V)) ∧
      ∀ M P a s t, ∅ ∈ M ∩ a → IsFunc s n (M ∩ a) → IsFunc t (succ n) M → IsPrepend t a s n →
        (t ∈ SatP M P c' ↔ s ∈ SatP (M ∩ a) (M ∩ a ∩ P) c)) (fun c ih n hn => ?_) c
  have hF : ∀ {M s n : V}, n ∈ (omega : V) → IsFunc s n M → s ∈ FinSeq M :=
    fun hn hs => mem_FinSeq.2 ⟨_, hn, hs⟩
  have hM : ∀ {M a s n : V}, IsFunc s n (M ∩ a) → IsFunc s n M := fun hs =>
    hs.isFn.isFunc fun i hi => (mem_inter.1 (hs.app_mem hi)).1
  have hn1 := succ_mem_omega hn
  by_cases h1 : ∃ i j, c = opair ∅ (opair i j)
  · obtain ⟨i, j, rfl⟩ := h1
    obtain ⟨i', hi, hi'⟩ := exists_index i
    obtain ⟨j', hj, hj'⟩ := exists_index j
    refine ⟨opair ∅ (opair i' j'), fun h => ?_, fun M P a s t h0 hs ht h => ?_⟩
    · have h' := of_opair_mem_Vs (of_opair_mem_Vs h).2
      exact num_opair_mem_Vs 0 (opair_mem_Vs isLim_omega (hi h'.1) (hj h'.2))
    · rw [mem_SatP_eq (hF hn1 ht), mem_SatP_eq (hF hn hs),
        hi' M a s t n hn (hM hs) ht h, hj' M a s t n hn (hM hs) ht h]
  by_cases h2 : ∃ i j, c = opair (succ ∅) (opair i j)
  · obtain ⟨i, j, rfl⟩ := h2
    obtain ⟨i', hi, hi'⟩ := exists_index i
    obtain ⟨j', hj, hj'⟩ := exists_index j
    refine ⟨opair (succ ∅) (opair i' j'), fun h => ?_, fun M P a s t h0 hs ht h => ?_⟩
    · have h' := of_opair_mem_Vs (of_opair_mem_Vs h).2
      exact num_opair_mem_Vs 1 (opair_mem_Vs isLim_omega (hi h'.1) (hj h'.2))
    · rw [mem_SatP_mem (hF hn1 ht), mem_SatP_mem (hF hn hs),
        hi' M a s t n hn (hM hs) ht h, hj' M a s t n hn (hM hs) ht h]
  by_cases h3 : ∃ a b, c = opair (succ (succ ∅)) (opair a b)
  · obtain ⟨d, b, rfl⟩ := h3
    obtain ⟨d', hd, hd'⟩ := ih d mem_tc_opair_left n hn
    obtain ⟨b', hb, hb'⟩ := ih b mem_tc_opair_right n hn
    refine ⟨opair (succ (succ ∅)) (opair d' b'), fun h => ?_, fun M P a s t h0 hs ht h => ?_⟩
    · have h' := of_opair_mem_Vs (of_opair_mem_Vs h).2
      exact num_opair_mem_Vs 2 (opair_mem_Vs isLim_omega (hd h'.1) (hb h'.2))
    · rw [mem_SatP_imp (hF hn1 ht), mem_SatP_imp (hF hn hs),
        hd' M P a s t h0 hs ht h, hb' M P a s t h0 hs ht h]
  by_cases h4 : ∃ a, c = opair (succ (succ (succ ∅))) a
  · obtain ⟨d, rfl⟩ := h4
    obtain ⟨d', hd, hd'⟩ := ih d mem_tc_opair (succ n) hn1
    -- the formula `∀ v, v ∈ v₀ → d'`
    refine ⟨opair (succ (succ (succ ∅))) (opair (succ (succ ∅))
        (opair (opair (succ ∅) (opair (succ n) ∅)) d')), fun h => ?_,
          fun M P a s t h0 hs ht h => ?_⟩
    · exact num_opair_mem_Vs 3 (num_opair_mem_Vs 2 (opair_mem_Vs isLim_omega
        (num_opair_mem_Vs 1 (opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega hn1)
          (ord_mem_Vs isLim_omega empty_mem_omega))) (hd (of_opair_mem_Vs h).2)))
    · rw [mem_SatP_all (hF hn1 ht), mem_SatP_all (hF hn hs)]
      have key : ∀ x, x ∈ M → (snoc t x ∈ SatP M P (opair (succ (succ ∅))
          (opair (opair (succ ∅) (opair (succ n) ∅)) d')) ↔
            (x ∈ a → snoc t x ∈ SatP M P d')) := fun x hx => by
        have h6 := hF (succ_mem_omega hn1) (isFunc_snoc ht hx)
        rw [mem_SatP_imp h6, mem_SatP_mem h6, app_snoc_last ht hx,
          app_snoc_of_mem ht hx (empty_mem_succ_of_mem_omega hn), h.1]
      constructor
      · intro h7 x hx
        obtain ⟨hxM, hxa⟩ := mem_inter.1 hx
        exact (hd' M P a _ _ h0 (isFunc_snoc hs hx) (isFunc_snoc ht hxM)
          (h.snoc hn (hM hs) ht hxM)).1 ((key x hxM).1 (h7 x hxM) hxa)
      · intro h7 x hxM
        refine (key x hxM).2 fun hxa => ?_
        have hx := mem_inter.2 ⟨hxM, hxa⟩
        exact (hd' M P a _ _ h0 (isFunc_snoc hs hx) (isFunc_snoc ht hxM)
          (h.snoc hn (hM hs) ht hxM)).2 (h7 x hx)
  by_cases h5 : ∃ i, c = opair (succ (succ (succ (succ ∅)))) i
  · obtain ⟨i, rfl⟩ := h5
    obtain ⟨i', hi, hi'⟩ := exists_index i
    refine ⟨opair (succ (succ (succ (succ ∅)))) i',
      fun h => num_opair_mem_Vs 4 (hi (of_opair_mem_Vs h).2), fun M P a s t h0 hs ht h => ?_⟩
    rw [mem_SatP_pred (hF hn1 ht), mem_SatP_pred (hF hn hs), hi' M a s t n hn (hM hs) ht h,
      mem_inter (z := app s i), and_iff_right (app_mem_of_empty_mem hs h0)]
  · exact ⟨∅, fun _ => ord_mem_Vs isLim_omega empty_mem_omega, fun M P a s t h0 hs ht h =>
      iff_of_false (not_mem_SatP_empty (hF hn1 ht))
        (not_mem_SatP_of_ne (hF hn hs) h1 h2 h3 h4 h5)⟩

/-! ### Elementary submodels and embeddings -/

theorem IsPrepend.cmp {t y s n X M j j' : V} (h : IsPrepend t y s n) (hn : n ∈ (omega : V))
    (hs : IsFunc s n X) (ht : IsFunc t (succ n) M) (hj' : ∀ i, i ∈ n → app j' (app s i) =
      app j (app s i)) : IsPrepend (SetModel.cmp j t) (app j y) (SetModel.cmp j' s) n := by
  refine ⟨by rw [app_cmp ht (empty_mem_succ_of_mem_omega hn), h.1], fun i hi => ?_⟩
  rw [app_cmp ht (succ_mem_succ_of_mem_nat hn hi), app_cmp hs hi, h.2 i hi, hj' i hi]

/-- An elementary submodel `X` of `M` is an elementary submodel of `(M, y)`, if `y ∈ X`. -/
theorem IsElemSub.isElemSubP {X M y : V} (h : IsElemSub X M) (h0 : ∅ ∈ X) (hy : y ∈ X)
    (hyM : y ⊆ M) : IsElemSubP X M y := by
  refine ⟨h.1, fun c hc s hs => ?_⟩
  obtain ⟨c', h1, h2⟩ := exists_code_param c
  obtain ⟨n, -, hf⟩ := mem_FinSeq.1 hs
  obtain ⟨hn, t, ht, hts⟩ := exists_prepend hs hf hy
  have hM : ∀ {s n : V}, IsFunc s n X → IsFunc s n M := fun hs =>
    hs.isFn.isFunc fun i hi => h.1 _ (hs.app_mem hi)
  rw [← h2 X y s t n hn h0 hf ht hts, h.2 c' (h1 hc) t (mem_FinSeq.2 ⟨_, succ_mem_omega hn, ht⟩),
    h2 M y s t n hn (h.1 _ h0) (hM hf) (hM ht) hts,
    show M ∩ y = y from ext fun z => mem_inter.trans (and_iff_right_of_imp (hyM z))]

/-- An elementary embedding `j : X → M` is an elementary embedding of `(X, X ∩ y)` in `(M, y)`, if
`y ∈ X` and `j(y) = y`. -/
theorem IsElemEmb.isElemEmbP {j X M y : V} (h : IsElemEmb j X M) (h0 : ∅ ∈ X)
    (h0' : ∅ ∈ M) (hy : y ∈ X) (hjy : app j y = y) (hyM : y ⊆ M) :
    IsElemEmbP j X (X ∩ y) M y := by
  refine ⟨h.1, fun c hc s hs => ?_⟩
  obtain ⟨c', h1, h2⟩ := exists_code_param c
  obtain ⟨n, -, hf⟩ := mem_FinSeq.1 hs
  obtain ⟨hn, t, ht, hts⟩ := exists_prepend hs hf hy
  have h3 := hts.cmp (j := j) hn hf ht fun _ _ => rfl
  rw [hjy] at h3
  rw [← h2 X y s t n hn h0 hf ht hts, h.2 c' (h1 hc) t (mem_FinSeq.2 ⟨_, succ_mem_omega hn, ht⟩),
    h2 M y _ _ n hn h0' (isFunc_cmp h.1 hf) (isFunc_cmp h.1 ht) h3,
    show M ∩ y = y from ext fun z => mem_inter.trans (and_iff_right_of_imp (hyM z))]

section Bound

variable {j X M P a : V} (h0 : ∅ ∈ X) (h0a : ∅ ∈ a) (ha : a ∈ X) (haM : a ⊆ M) (hP : P ⊆ a)

include h0 h0a ha haM hP

/-- If `X` is an elementary submodel of `(M, P)` and `a ∈ X`, then `X ∩ a` is an elementary submodel
of `(a, P)`. -/
theorem IsElemSubP.inter (h : IsElemSubP X M P) : IsElemSubP (X ∩ a) a P := by
  refine ⟨fun x hx => (mem_inter.1 hx).2, fun c hc s hs => ?_⟩
  obtain ⟨n, hn, hf⟩ := mem_FinSeq.1 hs
  have hfX : IsFunc s n X := hf.isFn.isFunc fun i hi => (mem_inter.1 (hf.app_mem hi)).1
  obtain ⟨-, t, ht, hts⟩ := exists_prepend (mem_FinSeq.2 ⟨n, hn, hfX⟩) hfX ha
  obtain ⟨c', h1, h2⟩ := exists_code_bound c n hn
  have hMa : M ∩ a = a := ext fun z => mem_inter.trans (and_iff_right_of_imp (haM z))
  have haP : a ∩ P = P := ext fun z => mem_inter.trans (and_iff_right_of_imp (hP z))
  have h3 := h2 X (X ∩ P) a s t (mem_inter.2 ⟨h0, h0a⟩) hf ht hts
  have h4 := h2 M P a s t (by rwa [hMa]) (by
    rw [hMa]; exact hf.isFn.isFunc fun i hi => (mem_inter.1 (hf.app_mem hi)).2)
    (ht.isFn.isFunc fun i hi => h.1 _ (ht.app_mem hi)) hts
  rw [hMa, haP] at h4
  rw [show X ∩ a ∩ (X ∩ P) = X ∩ a ∩ P from ext fun z => by simp only [mem_inter]; tauto] at h3
  rw [← h3, ← h4, h.2 c' (h1 hc) t (mem_FinSeq.2 ⟨_, succ_mem_omega hn, ht⟩)]

/-- If `j : (X, X ∩ P) → (M, P)` is an elementary embedding, `a ∈ X` and `j(a) = a`, then the
restriction of `j` to `X ∩ a` is an elementary embedding in `(a, P)`. -/
theorem IsElemEmbP.restrict (h : IsElemEmbP j X (X ∩ P) M P) (hja : app j a = a)
    (hm : ∀ x, x ∈ X → x ∈ a → app j x ∈ a) :
    IsElemEmbP (lam (X ∩ a) (app j)) (X ∩ a) (X ∩ a ∩ P) a P := by
  have hj : IsFunc (lam (X ∩ a) (app j)) (X ∩ a) a := (isFn_lam _).isFunc fun x hx => by
    rw [app_lam hx]; exact hm x (mem_inter.1 hx).1 (mem_inter.1 hx).2
  refine ⟨hj, fun c hc s hs => ?_⟩
  obtain ⟨n, hn, hf⟩ := mem_FinSeq.1 hs
  have hfX : IsFunc s n X := hf.isFn.isFunc fun i hi => (mem_inter.1 (hf.app_mem hi)).1
  obtain ⟨-, t, ht, hts⟩ := exists_prepend (mem_FinSeq.2 ⟨n, hn, hfX⟩) hfX ha
  obtain ⟨c', h1, h2⟩ := exists_code_bound c n hn
  have hMa : M ∩ a = a := ext fun z => mem_inter.trans (and_iff_right_of_imp (haM z))
  have haP : a ∩ P = P := ext fun z => mem_inter.trans (and_iff_right_of_imp (hP z))
  have h5 := hts.cmp (j := j) (j' := lam (X ∩ a) (app j)) hn hfX ht fun i hi =>
    app_lam (hf.app_mem hi)
  rw [hja] at h5
  have h3 := h2 X (X ∩ P) a s t (mem_inter.2 ⟨h0, h0a⟩) hf ht hts
  have h4 := h2 M P a _ _ (by rwa [hMa]) (by rw [hMa]; exact isFunc_cmp hj hf)
    (isFunc_cmp h.1 ht) h5
  rw [hMa, haP] at h4
  rw [show X ∩ a ∩ (X ∩ P) = X ∩ a ∩ P from ext fun z => by simp only [mem_inter]; tauto] at h3
  rw [← h3, ← h4, h.2 c' (h1 hc) t (mem_FinSeq.2 ⟨_, succ_mem_omega hn, ht⟩)]

end Bound

/-! ### The last level of `V_{α+1}` -/

/-- The formula "every element of an element of the structure belongs to `v₀`". -/
def topF : L.BoundedFormula Empty 1 := ∀' ∀' ((&2 ∈' &1) ⟹ (&2 ∈' &0))

omit [IsZF V] in
theorem rIn_topF {M z : V} : RIn M topF ![z] ↔ ∀ u, u ∈ M → ∀ w, w ∈ M → w ∈ u → w ∈ z := Iff.rfl

theorem Vs_mem_Vs_succ {α : V} (hα : IsOrd α) : Vs α ∈ Vs (succ α) := by
  rw [Vs_succ hα]; exact mem_power.2 (Subset.refl _)

theorem eq_Vs_of_topF {α z : V} (hα : IsOrd α) (hz : z ∈ Vs (succ α))
    (h : RIn (Vs (succ α)) topF ![z]) : z = Vs α := by
  rw [Vs_succ hα] at hz
  refine ext fun w => ⟨fun hw => mem_power.1 hz w hw, fun hw => ?_⟩
  exact rIn_topF.1 h _ (Vs_mem_Vs_succ hα) w
    (isTrans_Vs hα.succ _ (Vs_mem_Vs_succ hα) w hw) hw

/-- The set `V_α` belongs to every elementary submodel of `V_{α+1}`. -/
theorem IsElemSub.Vs_mem {X α : V} (hα : IsOrd α) (h : IsElemSub X (Vs (succ α))) :
    Vs α ∈ X ∧ RIn X topF ![Vs α] := by
  have h1 := h.rIn_iff (∼(∀' ∼topF)) (c := Fin.elim0) fun i => i.elim0
  have hs : ∀ z : V, (Fin.snoc (Fin.elim0 : Fin 0 → V) z : Fin 1 → V) = ![z] := fun z => by
    funext i; fin_cases i; rfl
  have h2 : ∃ z, z ∈ X ∧ RIn X topF ![z] := by
    by_contra hcon
    refine h1.2 (fun h3 => h3 _ (Vs_mem_Vs_succ hα) ?_) fun z hz h3 => hcon ⟨z, hz, hs z ▸ h3⟩
    rw [hs]
    refine rIn_topF.2 fun u hu w _ hw => ?_
    rw [Vs_succ hα] at hu
    exact mem_power.1 hu w hw
  obtain ⟨z, hz, h3⟩ := h2
  have hc : ∀ i, (![z] : Fin 1 → V) i ∈ X := fun i => by fin_cases i; exact hz
  obtain rfl := eq_Vs_of_topF hα (h.1 z hz) ((h.rIn_iff topF hc).1 h3)
  exact ⟨hz, h3⟩

/-- The elementary embeddings of elementary submodels of `V_{α+1}` in `V_{α+1}` fix `V_α`. -/
theorem IsElemEmb.app_Vs {j X α : V} (hα : IsOrd α)
    (h : IsElemSub X (Vs (succ α))) (hj : IsElemEmb j X (Vs (succ α))) :
    app j (Vs α) = Vs α := by
  obtain ⟨h1, h2⟩ := h.Vs_mem hα
  have h3 := (hj.setEmb.rIn topF ![Vs α] fun i => by fin_cases i; exact h1).2 h2
  refine eq_Vs_of_topF hα (hj.1.app_mem h1) ?_
  convert h3 using 1
  funext i; fin_cases i; rfl

/-- The formula "`v₀` is an element of `v₁`". -/
def elemF : L.BoundedFormula Empty 2 := &0 ∈' &1

omit [IsZF V] in
theorem rIn_elemF {M x y : V} : RIn M elemF ![x, y] ↔ x ∈ y := Iff.rfl

/-- An elementary embedding preserves the membership relation. -/
theorem IsElemEmb.app_mem_app {j X M x y : V} (hj : IsElemEmb j X M) (hx : x ∈ X)
    (hy : y ∈ X) (h : x ∈ y) : app j x ∈ app j y := by
  have h1 := (hj.setEmb.rIn elemF ![x, y] fun i => by
    fin_cases i <;> [exact hx; exact hy]).2 (rIn_elemF.2 h)
  rw [show (fun i => app j (![x, y] i)) = ![app j x, app j y] by
    funext i; fin_cases i <;> rfl] at h1
  exact rIn_elemF.1 h1

end SetModel
