module

public import SetModel.Embeddings.Cofinality
public import SetModel.UniversallyBaire.Trees

/-!
# A function on infinite sequences that takes all values on large sets

For every set `X` with at least two elements there is a partial function from the infinite sequences
of elements of `X` to `X` that takes all values on the sequences of elements of the range of `g`,
for every injection `g` of `X` in itself. This is a form, for sequences, of the theorem of Erdős and
Hajnal on `ω`-Jónsson functions, which is usually stated for the countably infinite subsets of `X`
and the subsets of `X` of the same size as `X`.

The proof is the one attributed to Galvin and Prikry.

* Choose a representative of every class of sequences that agree from some point on, and map a
  sequence to the value of its representative at the last place where the two differ.
* There is a subset `A` of `X`, of the same size as `X`, all of whose elements are values of this
  map on the sequences of elements of `B`, for every `B ⊆ A` of the size of `X`
  (`exists_large_values`). Otherwise there is a descending sequence of sets `A_n` with elements `a_n
  ∈ A_n` that are not values on `A_{n+1}`, and the sequence of the `a_n` gives a contradiction.
* An injection of `X` in `A` carries the function from `A` back to `X`.

The combinatorial core of the proof of the Kunen inconsistency uses this function. It is given as a
set `F` of sequences: `s ∈ F` means that the sequence `s(1), s(2), …` has the value `s(0)`.

## References

* P. Erdős, A. Hajnal, *On a problem of B. Jónsson*, Bull. Acad. Polon. Sci. 14 (1966), 19–23.
* F. Galvin, K. Prikry, *Infinitary Jonsson algebras and partition relations*, Algebra
  Universalis 6 (1976), 367–376.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- The sequences `t` and `u` agree from some point on. -/
def TailEq (t u : V) : Prop :=
  ∃ m, m ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → m ∈ k → app u k = app t k

@[defn] protected theorem DP.tailEq {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => TailEq (f c) (g c) := by unfold TailEq; prove_def

/-- `y` is the value of `r` at the last place, after the first one, where `t` and `r` differ. -/
def LastDiff (r t y : V) : Prop :=
  ∃ n, n ∈ (omega : V) ∧ n ≠ ∅ ∧ app r n = y ∧ app t n ≠ y ∧
    ∀ k, k ∈ (omega : V) → n ∈ k → app t k = app r k

@[defn] protected theorem DP.lastDiff {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => LastDiff (f c) (g c) (h c) := by unfold LastDiff; prove_def

theorem TailEq.refl (t : V) : TailEq t t := ⟨∅, empty_mem_omega, fun _ _ _ => rfl⟩

theorem union_mem_omega {m n : V} (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) :
    ∃ k, k ∈ (omega : V) ∧ m ⊆ k ∧ n ⊆ k := by
  rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hn) with h | h
  · exact ⟨n, hn, (isOrd_of_mem_omega hn).1 _ h, Subset.refl _⟩
  · exact ⟨m, hm, Subset.refl _, h⟩

theorem TailEq.symm {t u : V} (h : TailEq t u) : TailEq u t :=
  let ⟨m, hm, h⟩ := h; ⟨m, hm, fun k hk hmk => (h k hk hmk).symm⟩

theorem TailEq.trans {t u v : V} (h : TailEq t u) (h' : TailEq u v) : TailEq t v := by
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨m', hm', h'⟩ := h'
  obtain ⟨k, hk, h1, h2⟩ := union_mem_omega hm hm'
  refine ⟨k, hk, fun i hi hki => ?_⟩
  have hiO := isOrd_of_mem_omega hi
  have hkO := isOrd_of_mem_omega hk
  have key : ∀ {m : V}, m ∈ (omega : V) → m ⊆ k → m ∈ i := fun hm hmk =>
    (isOrd_of_mem_omega hm).mem_of_subset_of_mem hiO hmk hki
  exact (h' i hi (key hm' h2)).trans (h i hi (key hm h1))

theorem LastDiff.unique {r t y y' : V} (h : LastDiff r t y) (h' : LastDiff r t y') : y = y' := by
  obtain ⟨n, hn, -, rfl, h1, h2⟩ := h
  obtain ⟨n', hn', -, rfl, h1', h2'⟩ := h'
  rcases (isOrd_of_mem_omega hn).trichotomy (isOrd_of_mem_omega hn') with h | rfl | h
  · exact (h1' (h2 _ hn' h)).elim
  · rfl
  · exact (h1 (h2' _ hn h)).elim

theorem LastDiff.congr {r t t' y : V} (ht : ∀ k, k ∈ (omega : V) → k ≠ ∅ → app t k = app t' k)
    (h : LastDiff r t y) : LastDiff r t' y := by
  obtain ⟨n, hn, h0, rfl, h1, h2⟩ := h
  exact ⟨n, hn, h0, rfl, by rwa [← ht n hn h0],
    fun k hk hnk => by rw [← ht k hk (nonempty_iff.2 ⟨n, hnk⟩)]; exact h2 k hk hnk⟩

theorem tailEq_of_eq {t t' : V} (ht : ∀ k, k ∈ (omega : V) → k ≠ ∅ → app t k = app t' k) :
    TailEq t t' :=
  ⟨∅, empty_mem_omega, fun k hk h => (ht k hk (nonempty_iff.2 ⟨∅, h⟩)).symm⟩

/-- There is a choice of representatives of the sequences that agree from some point on. -/
theorem exists_representatives (X : V) : ∃ r : V, IsFn r (funcs omega X) ∧
    (∀ t, t ∈ funcs omega X → TailEq t (app r t)) ∧
    ∀ t t', t ∈ funcs omega X → t' ∈ funcs omega X → TailEq t t' → app r t = app r t' := by
  obtain ⟨g, hg⟩ := exists_choice (funcs omega X)
  have hE : ∀ t u : V, u ∈ sep (funcs omega X) (fun u => TailEq t u) ↔
      u ∈ funcs omega X ∧ TailEq t u := fun t u => mem_sep
  refine ⟨lam (funcs omega X) fun t => app g (sep (funcs omega X) fun u => TailEq t u),
    isFn_lam _, fun t ht => ?_, fun t t' ht ht' h => ?_⟩
  · rw [app_lam ht]
    exact ((hE t _).1 (hg _ (fun u hu => ((hE t u).1 hu).1)
      (nonempty_iff.2 ⟨t, (hE t t).2 ⟨ht, .refl t⟩⟩))).2
  · rw [app_lam ht, app_lam ht']
    congr 1
    exact ext fun u => by
      rw [hE, hE]
      exact and_congr_right fun _ => ⟨fun h1 => h.symm.trans h1, fun h1 => h.trans h1⟩

/-- There is a set `A` of the size of `X` such that all elements of `A` are values of sequences of
elements of `B`, for all subsets `B` of `A` of the size of `X`. -/
theorem exists_large_values {X r b₀ b₁ : V} (hb₀ : b₀ ∈ X) (hb₁ : b₁ ∈ X) (hb : b₀ ≠ b₁)
    (hr : ∀ t, t ∈ funcs omega X → TailEq t (app r t))
    (hr' : ∀ t t', t ∈ funcs omega X → t' ∈ funcs omega X → TailEq t t' → app r t = app r t') :
    ∃ A, A ⊆ X ∧ X ≼ᶜ A ∧ ∀ B, B ⊆ A → X ≼ᶜ B → ∀ a, a ∈ A →
      ∃ t, t ∈ funcs omega B ∧ LastDiff (app r t) t a := by
  by_contra hcon
  have hS : ∀ A, A ∈ sep (power X) (fun A => X ≼ᶜ A) ↔ A ⊆ X ∧ X ≼ᶜ A := fun A => by
    rw [mem_sep, mem_power]
  obtain ⟨G, -, hG⟩ := exists_fn (R := fun A B => B ⊆ A ∧ X ≼ᶜ B ∧ ∃ a, a ∈ A ∧
      ∀ t, t ∈ funcs omega B → ¬ LastDiff (app r t) t a) (sep (power X) fun A => X ≼ᶜ A)
    (fun A hA => by
      by_contra h
      refine hcon ⟨A, ((hS A).1 hA).1, ((hS A).1 hA).2, fun B hB hXB a ha => ?_⟩
      by_contra h'
      exact h ⟨B, hB, hXB, a, ha, fun t ht hd => h' ⟨t, ht, hd⟩⟩)
  obtain ⟨a, -, ha⟩ := exists_fn (R := fun A a => a ∈ A ∧
      ∀ t, t ∈ funcs omega (app G A) → ¬ LastDiff (app r t) t a) (sep (power X) fun A => X ≼ᶜ A)
    (fun A hA => (hG A hA).2.2)
  let A : V → V := fun k => natRec X (fun _ R => app G R) k
  have hAd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => A (f c) :=
    fun hf => by prove_def
  have hA0 : A ∅ = X := natRec_empty (by prove_def)
  have hAs : ∀ {k}, k ∈ (omega : V) → A (succ k) = app G (A k) :=
    fun hk => natRec_succ (by prove_def) hk
  have hAS : ∀ k, k ∈ (omega : V) → A k ∈ sep (power X) (fun A => X ≼ᶜ A) := fun k hk => by
    refine omega_induction (P := fun k => A k ∈ sep (power X) fun A => X ≼ᶜ A) (by prove_def) ?_
      (fun k hk ih => ?_) hk
    · rw [hA0]; exact (hS X).2 ⟨Subset.refl X, LeC.refl X⟩
    · rw [hAs hk]
      exact (hS _).2 ⟨Subset.trans (hG _ ih).1 ((hS _).1 ih).1, (hG _ ih).2.1⟩
  have hmono : ∀ i, i ∈ (omega : V) → ∀ k, k ∈ (omega : V) → i ⊆ k → A k ⊆ A i :=
      fun i hi k hk => by
    refine omega_induction (P := fun k => i ⊆ k → A k ⊆ A i) (by prove_def) (fun h => ?_)
      (fun k hk ih h => ?_) hk
    · rw [show i = ∅ from eq_empty_iff.2 fun z hz => notMem_empty z (h z hz)]; exact Subset.refl _
    · rcases ((isOrd_of_mem_omega hi).subset_iff (isOrd_of_mem_omega hk).succ).1 h with h1 | rfl
      · rw [hAs hk]
        exact Subset.trans (hG _ (hAS k hk)).1
          (ih (((isOrd_of_mem_omega hi).mem_succ_iff (isOrd_of_mem_omega hk)).1 h1))
      · exact Subset.refl _
  -- the sequence of the elements that are not values
  let s : V := lam omega fun k => app a (A k)
  have hs : ∀ k, k ∈ (omega : V) → app s k = app a (A k) := fun k hk => app_lam hk
  have hsA : ∀ k, k ∈ (omega : V) → app a (A k) ∈ A k := fun k hk => (ha _ (hAS k hk)).1
  have hsX : s ∈ funcs omega X := mem_funcs.2 ((isFn_lam _).isFunc fun k hk => by
    rw [hs k hk]; exact ((hS _).1 (hAS k hk)).1 _ (hsA k hk))
  obtain ⟨m, hm, hms⟩ := hr s hsX
  have hn : succ m ∈ (omega : V) := succ_mem_omega hm
  have hn' : succ (succ m) ∈ (omega : V) := succ_mem_omega hn
  have hrn := hms _ hn (mem_succ.2 (.inr rfl))
  -- an element of the next set that is not the element at `succ m`
  obtain ⟨b, hbA, hbne⟩ : ∃ b, b ∈ A (succ (succ m)) ∧ b ≠ app s (succ m) := by
    obtain ⟨f, hf, hfi⟩ := ((hS _).1 (hAS _ hn')).2
    by_contra h
    have h1 : ∀ b, b ∈ X → app f b = app s (succ m) := fun b hb => by
      by_contra h2; exact h ⟨_, hf.app_mem hb, h2⟩
    exact hb (hfi _ _ hb₀ hb₁ ((h1 _ hb₀).trans (h1 _ hb₁).symm))
  obtain ⟨t, ht, htv⟩ := exists_fn_of_unique (R := fun k y =>
      (succ m ∈ k ∧ y = app s k) ∨ (succ m ∉ k ∧ y = b)) (omega : V)
    (fun k _ => by
      by_cases h : succ m ∈ k
      · exact ⟨_, .inl ⟨h, rfl⟩⟩
      · exact ⟨_, .inr ⟨h, rfl⟩⟩)
    (fun k _ y z h1 h2 => by
      rcases h1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases h2 with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
        first | rfl | exact (h1 h2).elim | exact (h2 h1).elim)
  have ht1 : ∀ k, k ∈ (omega : V) → succ m ∈ k → app t k = app s k := fun k hk h =>
    (htv k hk).elim (fun h1 => h1.2) fun h1 => (h1.1 h).elim
  have ht2 : app t (succ m) = b := (htv _ hn).elim (fun h1 => (mem_irrefl _ h1.1).elim)
    fun h1 => h1.2
  have htA : t ∈ funcs omega (A (succ (succ m))) := mem_funcs.2 (ht.isFunc fun k hk => by
    rcases htv k hk with ⟨h1, h2⟩ | ⟨-, h2⟩
    · rw [h2, hs k hk]
      refine hmono _ hn' k hk (fun z hz => ?_) _ (hsA k hk)
      rcases mem_succ.1 hz with hz | rfl
      · exact (isOrd_of_mem_omega hk).trans hz h1
      · exact h1
    · rw [h2]; exact hbA)
  have htX : t ∈ funcs omega X := mem_funcs.2 ((mem_funcs.1 htA).isFn.isFunc fun k hk =>
    ((hS _).1 (hAS _ hn')).1 _ ((mem_funcs.1 htA).app_mem hk))
  have hst : TailEq s t := ⟨succ m, hn, ht1⟩
  refine (ha _ (hAS _ hn)).2 t (by rwa [← hAs hn]) ⟨succ m, hn, succ_ne_empty _, ?_, ?_, ?_⟩
  · rw [← hr' s t hsX htX hst, hrn, hs _ hn]
  · rw [ht2, ← hs _ hn]; exact hbne
  · intro k hk hnk
    rw [← hr' s t hsX htX hst, ht1 k hk hnk,
      hms k hk ((isOrd_of_mem_omega hk).trans (mem_succ.2 (.inr rfl)) hnk)]

/-- **The theorem of Erdős and Hajnal** on `ω`-Jónsson functions, for sequences: for every set `X`
with at least two elements there is a set `F` of sequences of elements of `X` such that the value
`s(0)` of a sequence `s` in `F` depends only on `s(1), s(2), …`, and such that for every injection
`g` of `X` in itself all elements of `X` are values `s(0)` of sequences `s` in `F` whose other
elements are in the range of `g`. -/
theorem exists_jonsson {X b₀ b₁ : V} (hb₀ : b₀ ∈ X) (hb₁ : b₁ ∈ X) (hb : b₀ ≠ b₁) :
    ∃ F, F ⊆ funcs omega X ∧
      (∀ s, s ∈ F → ∀ s', s' ∈ F → (∀ k, k ∈ (omega : V) → k ≠ ∅ → app s k = app s' k) →
        app s ∅ = app s' ∅) ∧
      ∀ g, IsInj g X X → ∀ y, y ∈ X → ∃ s, s ∈ F ∧ app s ∅ = y ∧
        ∀ k, k ∈ (omega : V) → k ≠ ∅ → ∃ x, x ∈ X ∧ app s k = app g x := by
  obtain ⟨r, -, hr, hr'⟩ := exists_representatives X
  obtain ⟨A, hAX, ⟨e, he, hei⟩, hA⟩ := exists_large_values hb₀ hb₁ hb hr hr'
  let C : V → V := fun s => lam omega fun k => app e (app s k)
  have hCd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => C (f c) :=
    fun hf => by prove_def
  have hC : ∀ s {k}, k ∈ (omega : V) → app (C s) k = app e (app s k) := fun s k hk => app_lam hk
  have hCX : ∀ {s}, s ∈ funcs omega X → C s ∈ funcs omega X := fun {s} hs =>
    mem_funcs.2 ((isFn_lam _).isFunc fun k hk => by
      rw [hC s hk]; exact hAX _ (he.app_mem ((mem_funcs.1 hs).app_mem hk)))
  have hF : ∀ s, s ∈ sep (funcs omega X) (fun s => LastDiff (app r (C s)) (C s) (app e (app s ∅))) ↔
      s ∈ funcs omega X ∧ LastDiff (app r (C s)) (C s) (app e (app s ∅)) := fun s => mem_sep
  refine ⟨_, fun s hs => ((hF s).1 hs).1, fun s hs s' hs' h => ?_, fun g hg y hy => ?_⟩
  · obtain ⟨hs, h1⟩ := (hF s).1 hs
    obtain ⟨hs', h1'⟩ := (hF s').1 hs'
    have h2 : ∀ k, k ∈ (omega : V) → k ≠ ∅ → app (C s) k = app (C s') k := fun k hk h0 => by
      rw [hC s hk, hC s' hk, h k hk h0]
    rw [hr' _ _ (hCX hs) (hCX hs') (tailEq_of_eq h2)] at h1
    exact hei _ _ ((mem_funcs.1 hs).app_mem empty_mem_omega)
      ((mem_funcs.1 hs').app_mem empty_mem_omega) ((h1.congr h2).unique h1')
  · have hB : ∀ z, z ∈ sep A (fun z => ∃ x, x ∈ X ∧ z = app e (app g x)) ↔
        z ∈ A ∧ ∃ x, x ∈ X ∧ z = app e (app g x) := fun z => mem_sep
    obtain ⟨t, ht, hta⟩ := hA (sep A fun z => ∃ x, x ∈ X ∧ z = app e (app g x))
      (fun z hz => ((hB z).1 hz).1)
      (leC_of (F := fun x => app e (app g x))
        (fun x hx => (hB _).2 ⟨he.app_mem (hg.1.app_mem hx), x, hx, rfl⟩) fun x x' hx hx' h =>
          hg.2 _ _ hx hx' (hei _ _ (hg.1.app_mem hx) (hg.1.app_mem hx') h))
      (app e y) (he.app_mem hy)
    have ht' := mem_funcs.1 ht
    obtain ⟨s, hs, hsv⟩ := exists_fn (R := fun k z => (k = ∅ ∧ z = y) ∨
        (k ≠ ∅ ∧ ∃ x, x ∈ X ∧ z = app g x ∧ app t k = app e z)) (omega : V) fun k hk => by
      by_cases h0 : k = ∅
      · exact ⟨y, .inl ⟨h0, rfl⟩⟩
      · obtain ⟨-, x, hx, h⟩ := (hB _).1 (ht'.app_mem hk)
        exact ⟨_, .inr ⟨h0, x, hx, rfl, h⟩⟩
    have hs0 : app s ∅ = y :=
      (hsv ∅ empty_mem_omega).elim (fun h => h.2) fun h => (h.1 rfl).elim
    have hs1 : ∀ k, k ∈ (omega : V) → k ≠ ∅ →
        ∃ x, x ∈ X ∧ app s k = app g x ∧ app t k = app e (app s k) := fun k hk h0 =>
      (hsv k hk).elim (fun h => (h0 h.1).elim) fun h => h.2
    have hsX : s ∈ funcs omega X := mem_funcs.2 (hs.isFunc fun k hk => by
      by_cases h0 : k = ∅
      · rw [h0, hs0]; exact hy
      · obtain ⟨x, hx, h, -⟩ := hs1 k hk h0
        rw [h]; exact hg.1.app_mem hx)
    have htX : t ∈ funcs omega X := mem_funcs.2 (ht'.isFn.isFunc fun k hk =>
      hAX _ ((hB _).1 (ht'.app_mem hk)).1)
    have h2 : ∀ k, k ∈ (omega : V) → k ≠ ∅ → app t k = app (C s) k := fun k hk h0 => by
      obtain ⟨x, hx, -, h⟩ := hs1 k hk h0
      rw [hC s hk, h]
    refine ⟨s, (hF s).2 ⟨hsX, ?_⟩, hs0, fun k hk h0 => ?_⟩
    · rw [← hr' _ _ htX (hCX hsX) (tailEq_of_eq h2), hs0]
      exact hta.congr h2
    · obtain ⟨x, hx, h, -⟩ := hs1 k hk h0
      exact ⟨x, hx, h⟩

end SetModel
