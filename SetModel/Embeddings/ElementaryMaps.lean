module

public import SetModel.Embeddings.PredicateSatisfaction
public import SetModel.OrdinalDefinability.HOD

/-!
# Elementary maps given by sets

Let `Θ` be an ordinal such that `V_Θ` reflects all formulas of the language of set theory. An
elementary submodel `X` of `V_Θ` and an elementary embedding `j : X → V_Θ` that belong to `V` then
give an elementary submodel of the universe and an elementary embedding of it in the universe
(`ElemMap`).

* `ElemMap.of_isElem`: the elementary map of `X` and `j`.
* `ElemMap.iff_of`, `ElemMap.map_of`: transfer of the uniformly definable notions.
* `ElemMap.isElemSubP_inter`, `ElemMap.isElemEmbP_restrict`: if `j` fixes `β` and `Y`, then its
  restriction to `X ∩ V_β` is an elementary embedding of `(X ∩ V_β, Y)` in `(V_β, Y)`, and `X ∩ V_β`
  is an elementary submodel of `(V_β, Y)`.
* `ElemMap.isElemEmb_restrict`: the restriction to `V_β` is an elementary embedding of `V_β` in
  `V_{j(β)}`, if `V_β ⊆ X`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

section Z

variable {V : Type u} [L.Structure V] [IsZ V]

/-- The set `m` is an elementary submodel of the universe, and the set `j` is, on `m`, an elementary
embedding of it in the universe. -/
structure ElemMap (m j : V) where
  /-- The submodel. -/
  M : L.ElementarySubstructure V
  mem_iff : ∀ x, x ∈ m ↔ x ∈ M
  /-- The embedding. -/
  e : M ↪ₑ[L] V
  e_apply : ∀ x : M, e x = app j x

end Z

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

theorem IsElemSub.rIn_iff {X M : V} (h : IsElemSub X M) (φ : L.BoundedFormula Empty n)
    {c : Fin n → V} (hc : ∀ i, c i ∈ X) : RIn X φ c ↔ RIn M φ c := by
  rw [← sq_mem_Sat φ hc, ← sq_mem_Sat φ fun i => h.1 _ (hc i)]
  exact h.2 _ (code_mem_Vs φ) _ (sq_mem_FinSeq hc)

/-- An elementary submodel of a rank-initial segment that reflects all formulas is an elementary
submodel of the universe. -/
noncomputable def IsElemSub.elementary {X Θ : V} (h : IsElemSub X (Vs Θ))
    (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) : L.ElementarySubstructure V :=
  Substructure.toElementarySubstructure ⟨{x | x ∈ X}, fun f => f.elim⟩ fun n φ x a ha => by
    have hd : (default : Empty → V) = Empty.elim := Subsingleton.elim _ _
    rw [hd] at ha ⊢
    let c : Fin n → V := fun i => (x i : V)
    have hc : ∀ i, c i ∈ X := fun i => (x i).property
    have hc' : ∀ i, c i ∈ Vs Θ := fun i => h.1 _ (hc i)
    -- the formula `∃ v, φ` holds in `V_Θ`, so in `X`
    have h2 := (hr n (∼(∀' ∼φ)) c hc').2 (by
      rw [BoundedFormula.realize_not, BoundedFormula.realize_all]
      exact fun h => h a ha)
    rw [← h.rIn_iff _ hc] at h2
    have h3 : ∃ u, u ∈ X ∧ RIn X φ (Fin.snoc c u) := by
      by_contra hcon
      exact h2 fun u hu h => hcon ⟨u, hu, h⟩
    obtain ⟨u, hu, h3⟩ := h3
    have hcu : ∀ i, (Fin.snoc c u : Fin (n + 1) → V) i ∈ X := fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hu
      · simpa using hc i
    exact ⟨⟨u, hu⟩, (hr _ φ _ fun i => h.1 _ (hcu i)).1 ((h.rIn_iff φ hcu).1 h3)⟩

@[simp] theorem IsElemSub.mem_elementary {X Θ : V} (h : IsElemSub X (Vs Θ))
    (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) {x : V} :
    x ∈ h.elementary hr ↔ x ∈ X := Iff.rfl

namespace ElemMap

variable {m j : V}

/-- An elementary submodel of `V_Θ` and an elementary embedding of it in `V_Θ`, where `V_Θ` reflects
all formulas. -/
noncomputable def of_isElem {X Θ : V} (h : IsElemSub X (Vs Θ)) (hj : IsElemEmb j X (Vs Θ))
    (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) : ElemMap X j where
  M := h.elementary hr
  mem_iff _ := Iff.rfl
  e := elemOf (fun x => app j x) fun n φ x => by
    have hx : ∀ i, (x i : V) ∈ X := fun i => (x i).property
    have h1 := hj.setEmb.rIn φ _ hx
    rw [h.rIn_iff φ hx, hr n φ _ fun i => h.1 _ (hx i),
      hr n φ _ fun i => hj.1.app_mem (hx i)] at h1
    refine h1.trans ?_
    have := (h.elementary hr).subtype.map_boundedFormula φ Empty.elim x
    rwa [show (h.elementary hr).subtype ∘ (Empty.elim : Empty → _) = Empty.elim from
      funext fun x => x.elim] at this
  e_apply _ := rfl

variable (H : ElemMap m j)

include H

/-! ### Transfer -/

theorem iff_of {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP P) (c : Fin n → V)
    (hc : ∀ i, c i ∈ m) : P ⟨V⟩ (fun i => app j (c i)) ↔ P ⟨V⟩ c := by
  let c' : Fin n → H.M := fun i => ⟨c i, (H.mem_iff _).1 (hc i)⟩
  have h1 := hP.map_iff H.e c'
  have h2 := hP.map_iff H.M.subtype c'
  simp only [H.e_apply] at h1
  exact h1.trans h2.symm

theorem exists_mem {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (hP : UP fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) (c : Fin n → V)
    (hc : ∀ i, c i ∈ m) (h : ∃ y, P ⟨V⟩ c y) : ∃ y, y ∈ m ∧ P ⟨V⟩ c y := by
  let c' : Fin n → H.M := fun i => ⟨c i, (H.mem_iff _).1 (hc i)⟩
  obtain ⟨y, hy⟩ := (hP.ex.map_iff H.M.subtype c').1 h
  refine ⟨y, (H.mem_iff _).2 y.property, ?_⟩
  have h1 := (hP.map_iff H.M.subtype (Fin.snoc c' y)).2 (by simpa using hy)
  convert h1 using 1
  · funext i; simp [Fin.init, c']
  · simp

theorem map_of {F : ∀ A : ZModel.{u}, (Fin n → A) → A} (hF : UT F) (c : Fin n → V)
    (hc : ∀ i, c i ∈ m) : F ⟨V⟩ c ∈ m ∧ app j (F ⟨V⟩ c) = F ⟨V⟩ fun i => app j (c i) := by
  obtain ⟨y, hy, h⟩ := H.exists_mem (P := fun A c y => y = F A c) hF c hc ⟨_, rfl⟩
  subst h
  refine ⟨hy, ?_⟩
  have h1 := (H.iff_of (P := fun A (c : Fin (n + 1) → A) => c (Fin.last n) = F A (Fin.init c)) hF
    (Fin.snoc c (F ⟨V⟩ c)) fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hy
      · simpa using hc i).2 (by simp)
  convert h1 using 1
  · simp
  · congr 1; funext i; simp [Fin.init]

theorem iff₁ {P : ∀ A : ZModel.{u}, A → Prop} (hP : UP fun A (c : Fin 1 → A) => P A (c 0)) {x : V}
    (hx : x ∈ m) : P ⟨V⟩ (app j x) ↔ P ⟨V⟩ x :=
  H.iff_of hP ![x] fun i => by fin_cases i; exact hx

theorem iff₂ {P : ∀ A : ZModel.{u}, A → A → Prop}
    (hP : UP fun A (c : Fin 2 → A) => P A (c 0) (c 1)) {x y : V} (hx : x ∈ m) (hy : y ∈ m) :
    P ⟨V⟩ (app j x) (app j y) ↔ P ⟨V⟩ x y :=
  H.iff_of hP ![x, y] fun i => by fin_cases i <;> [exact hx; exact hy]

theorem iff₃ {P : ∀ A : ZModel.{u}, A → A → A → Prop}
    (hP : UP fun A (c : Fin 3 → A) => P A (c 0) (c 1) (c 2)) {x y z : V} (hx : x ∈ m) (hy : y ∈ m)
    (hz : z ∈ m) : P ⟨V⟩ (app j x) (app j y) (app j z) ↔ P ⟨V⟩ x y z :=
  H.iff_of hP ![x, y, z] fun i => by fin_cases i <;> [exact hx; exact hy; exact hz]

theorem iff₄ {P : ∀ A : ZModel.{u}, A → A → A → A → Prop}
    (hP : UP fun A (c : Fin 4 → A) => P A (c 0) (c 1) (c 2) (c 3)) {x y z w : V} (hx : x ∈ m)
    (hy : y ∈ m) (hz : z ∈ m) (hw : w ∈ m) :
    P ⟨V⟩ (app j x) (app j y) (app j z) (app j w) ↔ P ⟨V⟩ x y z w :=
  H.iff_of hP ![x, y, z, w] fun i => by fin_cases i <;> [exact hx; exact hy; exact hz; exact hw]

theorem map₀ {F : ∀ A : ZModel.{u}, A} (hF : UT fun A (_ : Fin 0 → A) => F A) :
    F ⟨V⟩ ∈ m ∧ app j (F ⟨V⟩) = F ⟨V⟩ :=
  H.map_of hF Fin.elim0 fun i => i.elim0

theorem map₁ {F : ∀ A : ZModel.{u}, A → A} (hF : UT fun A (c : Fin 1 → A) => F A (c 0)) {x : V}
    (hx : x ∈ m) : F ⟨V⟩ x ∈ m ∧ app j (F ⟨V⟩ x) = F ⟨V⟩ (app j x) :=
  H.map_of hF ![x] fun i => by fin_cases i; exact hx

theorem map₂ {F : ∀ A : ZModel.{u}, A → A → A}
    (hF : UT fun A (c : Fin 2 → A) => F A (c 0) (c 1)) {x y : V} (hx : x ∈ m) (hy : y ∈ m) :
    F ⟨V⟩ x y ∈ m ∧ app j (F ⟨V⟩ x y) = F ⟨V⟩ (app j x) (app j y) :=
  H.map_of hF ![x, y] fun i => by fin_cases i <;> [exact hx; exact hy]

theorem map₃ {F : ∀ A : ZModel.{u}, A → A → A → A}
    (hF : UT fun A (c : Fin 3 → A) => F A (c 0) (c 1) (c 2)) {x y z : V} (hx : x ∈ m) (hy : y ∈ m)
    (hz : z ∈ m) : F ⟨V⟩ x y z ∈ m ∧ app j (F ⟨V⟩ x y z) = F ⟨V⟩ (app j x) (app j y) (app j z) :=
  H.map_of hF ![x, y, z] fun i => by fin_cases i <;> [exact hx; exact hy; exact hz]

theorem mem_iff_mem {x y : V} (hx : x ∈ m) (hy : y ∈ m) : app j x ∈ app j y ↔ x ∈ y :=
  H.iff₂ (P := fun _ x y => x ∈ y) (by prove_up) hx hy

theorem eq_iff_eq {x y : V} (hx : x ∈ m) (hy : y ∈ m) : app j x = app j y ↔ x = y :=
  H.iff₂ (P := fun _ x y => x = y) (by prove_up) hx hy

/-! ### Hereditarily finite sets and finite sequences -/

theorem nat {k : V} (hk : k ∈ (omega : V)) : k ∈ m ∧ app j k = k := by
  have h0 := H.map₀ (F := fun _ => ∅) (by prove_up)
  refine omega_induction (P := fun k => k ∈ m ∧ app j k = k) (by prove_def) h0
    (fun k _ ih => ?_) hk
  have h1 := H.map₁ (F := fun _ x => succ x) (by prove_up) ih.1
  exact ⟨h1.1, h1.2.trans (by rw [ih.2])⟩

theorem omega : (omega : V) ∈ m ∧ app j omega = SetModel.omega :=
  H.map₀ (F := fun _ => SetModel.omega) (by prove_up)

theorem of_mem_Vs_omega {x : V} (hx : x ∈ Vs (SetModel.omega : V)) : x ∈ m ∧ app j x = x := by
  obtain ⟨k, hk, rfl⟩ := exists_hfe hx
  have h1 := H.nat hk
  have h2 := H.map₁ (F := fun _ x => hfe x) (by prove_up) h1.1
  exact ⟨h2.1, h2.2.trans (by rw [h1.2])⟩

theorem finSeq_mem {X s : V} (hX : X ⊆ m) (hs : s ∈ FinSeq X) : s ∈ m :=
  FinSeq_induction (Q := fun s => s ∈ m) (H.nat empty_mem_omega).1
    (fun _ _ hx ih => (H.map₂ (F := fun _ s x => snoc s x) (by prove_up) ih (hX _ hx)).1) hs

/-- On the finite sequences, `j` acts on the values. -/
theorem app_finSeq {X s j' : V} (hX : X ⊆ m) (hs : s ∈ FinSeq X)
    (hj' : ∀ x, x ∈ X → app j' x = app j x) : app j s = SetModel.cmp j' s := by
  obtain ⟨k, hk, hf⟩ := mem_FinSeq.1 hs
  have hsm := H.finSeq_mem hX hs
  have h1 : IsFn (app j s) k := by
    have := (H.iff₂ (P := fun _ s k => IsFn s k) (by unfold IsFn IsFunc; prove_up) hsm
      (H.nat hk).1).2 hf.isFn
    rwa [(H.nat hk).2] at this
  have h2 : IsFn (SetModel.cmp j' s) k := by
    rw [SetModel.cmp, hf.dom_eq]; exact isFn_lam _
  refine h1.ext h2 fun i hi => ?_
  have hi' := H.nat (isOrd_omega.1 _ hk _ hi)
  rw [app_cmp hf hi, hj' _ (hf.app_mem hi)]
  have := H.map₂ (F := fun _ s i => app s i) (by prove_up) hsm hi'.1
  rw [this.2, hi'.2]

/-! ### Restriction to a rank-initial segment -/

section Restrict

variable {β Y : V} (hβ : β ∈ m) (hY : Y ∈ m)

include hβ hY

/-- The trace of the submodel on `V_β` is an elementary submodel of `(V_β, Y)`. -/
theorem isElemSubP_inter (h0 : ∅ ∈ β) : IsElemSubP (m ∩ Vs β) (Vs β) Y := by
  have hX : m ∩ Vs β ⊆ m := fun _ h => (mem_inter.1 h).1
  have hX' : m ∩ Vs β ⊆ Vs β := fun _ h => (mem_inter.1 h).2
  refine ⟨hX', fun c hc => ?_⟩
  have hF : ∀ {s : V}, s ∈ FinSeq (m ∩ Vs β) → s ∈ FinSeq (Vs β) := fun hs => by
    obtain ⟨k, hk, hf⟩ := mem_FinSeq.1 hs
    exact mem_FinSeq.2 ⟨k, hk, hf.isFn.isFunc fun a ha => hX' _ (hf.app_mem ha)⟩
  have ht := isTrans_Vs (isOrd_omega (V := V))
  have hm : ∀ {x y : V}, opair x y ∈ Vs (SetModel.omega : V) → y ∈ Vs (SetModel.omega : V) :=
    fun {x y} h => ht _ (ht _ h (upair x y) (by simp [opair])) _ (by simp)
  have hm' : ∀ {x y : V}, opair x y ∈ Vs (SetModel.omega : V) → x ∈ Vs (SetModel.omega : V) :=
    fun {x y} h => ht _ (ht _ h (upair x y) (by simp [opair])) _ (by simp)
  have hv0 : ∅ ∈ m ∩ Vs β :=
    mem_inter.2 ⟨(H.nat empty_mem_omega).1, mem_Vs'.2 ⟨∅, h0, fun z hz => (notMem_empty z hz).elim⟩⟩
  revert hc
  refine tc_induction (P := fun c => c ∈ Vs (SetModel.omega : V) → ∀ s, s ∈ FinSeq (m ∩ Vs β) →
    (s ∈ SatP (m ∩ Vs β) (m ∩ Vs β ∩ Y) c ↔ s ∈ SatP (Vs β) Y c)) (fun c ih hc s hs => ?_) c
  have hs' := hF hs
  -- the value of a sequence at any argument
  have hval : ∀ i, app s i ∈ m ∩ Vs β := fun i => by
    obtain ⟨k, hk, hf⟩ := mem_FinSeq.1 hs
    by_cases hi : i ∈ k
    · exact hf.app_mem hi
    · rwa [show app s i = ∅ from ext fun z => by
        rw [mem_app]
        refine iff_of_false ?_ (notMem_empty z)
        rintro ⟨y, hy, -⟩
        exact hi (opair_mem_prod.1 (hf.1 _ hy)).1]
  by_cases h1 : ∃ i j, c = opair ∅ (opair i j)
  · obtain ⟨i, j, rfl⟩ := h1
    rw [mem_SatP_eq hs, mem_SatP_eq hs']
  by_cases h2 : ∃ i j, c = opair (succ ∅) (opair i j)
  · obtain ⟨i, j, rfl⟩ := h2
    rw [mem_SatP_mem hs, mem_SatP_mem hs']
  by_cases h3 : ∃ a b, c = opair (succ (succ ∅)) (opair a b)
  · obtain ⟨a, b, rfl⟩ := h3
    rw [mem_SatP_imp hs, mem_SatP_imp hs', ih a mem_tc_opair_left (hm' (hm hc)) s hs,
      ih b mem_tc_opair_right (hm (hm hc)) s hs]
  by_cases h4 : ∃ a, c = opair (succ (succ (succ ∅))) a
  · obtain ⟨a, rfl⟩ := h4
    have ha := hm hc
    rw [mem_SatP_all hs, mem_SatP_all hs']
    constructor
    · intro h x hx
      by_contra hcon
      -- a counterexample in the submodel
      obtain ⟨x, hxm, hx, h5⟩ := H.exists_mem (n := 4)
        (P := fun _ c x => x ∈ Vs (c 0) ∧ snoc (c 1) x ∉ SatP (Vs (c 0)) (c 2) (c 3))
        (by prove_up) ![β, s, Y, a] (fun i => by
          fin_cases i <;> [exact hβ; exact H.finSeq_mem hX hs; exact hY;
            exact (H.of_mem_Vs_omega ha).1]) ⟨x, hx, hcon⟩
      have hx' : x ∈ m ∩ Vs β := mem_inter.2 ⟨hxm, hx⟩
      exact h5 ((ih a mem_tc_opair ha _ (snoc_mem_FinSeq hs hx')).1 (h x hx'))
    · exact fun h x hx => (ih a mem_tc_opair ha _ (snoc_mem_FinSeq hs hx)).2 (h x (hX' _ hx))
  by_cases h5 : ∃ i, c = opair (succ (succ (succ (succ ∅)))) i
  · obtain ⟨i, rfl⟩ := h5
    rw [mem_SatP_pred hs, mem_SatP_pred hs', mem_inter, and_iff_right (hval i)]
  · have key : ∀ {M P : V}, s ∈ FinSeq M → s ∉ SatP M P c := fun hs h => by
      rcases (mem_SatP hs).1 h with (⟨i, j, h, -⟩ | ⟨i, j, h, -⟩ | ⟨a, b, h, -⟩ | ⟨a, h, -⟩) |
        ⟨i, h, -⟩
      · exact h1 ⟨i, j, h⟩
      · exact h2 ⟨i, j, h⟩
      · exact h3 ⟨a, b, h⟩
      · exact h4 ⟨a, h⟩
      · exact h5 ⟨i, h⟩
    exact iff_of_false (key hs) (key hs')

/-- If `j` fixes `β` and `Y`, then its restriction to the trace of the submodel on `V_β` is an
elementary embedding in `(V_β, Y)`. -/
theorem isElemEmbP_restrict (h0 : ∅ ∈ β) (hjβ : app j β = β) (hjY : app j Y = Y) :
    IsElemEmbP (lam (m ∩ Vs β) (app j)) (m ∩ Vs β) (m ∩ Vs β ∩ Y) (Vs β) Y := by
  have hX : m ∩ Vs β ⊆ m := fun _ h => (mem_inter.1 h).1
  have hVβ := H.map₁ (F := fun _ β => Vs β) (by prove_up) hβ
  rw [hjβ] at hVβ
  refine ⟨(isFn_lam _).isFunc fun x hx => ?_, fun c hc s hs => ?_⟩
  · rw [app_lam hx]
    have := (H.mem_iff_mem (hX _ hx) hVβ.1).2 (mem_inter.1 hx).2
    rwa [hVβ.2] at this
  · rw [(H.isElemSubP_inter hβ hY h0).2 c hc s hs]
    have hc' := H.of_mem_Vs_omega hc
    have h1 := H.iff₄ (P := fun _ s β Y c => s ∈ SatP (Vs β) Y c) (by prove_up)
      (H.finSeq_mem hX hs) hβ hY hc'.1
    rw [hjβ, hjY, hc'.2, H.app_finSeq hX hs (j' := lam (m ∩ Vs β) (app j)) fun x hx =>
      app_lam hx] at h1
    exact h1.symm

end Restrict

/-- The restriction of `j` to `V_β` is an elementary embedding of `V_β` in `V_{j(β)}`, if `V_β` is
part of the submodel. -/
theorem isElemEmb_restrict {β : V} (hβ : β ∈ m) (hsub : Vs β ⊆ m) :
    IsElemEmb (lam (Vs β) (app j)) (Vs β) (Vs (app j β)) := by
  have hVβ := H.map₁ (F := fun _ β => Vs β) (by prove_up) hβ
  refine ⟨(isFn_lam _).isFunc fun x hx => ?_, fun c hc s hs => ?_⟩
  · rw [app_lam hx]
    have := (H.mem_iff_mem (hsub _ hx) hVβ.1).2 hx
    rwa [hVβ.2] at this
  · have hc' := H.of_mem_Vs_omega hc
    have h1 := H.iff₃ (P := fun _ s β c => s ∈ Sat (Vs β) c) (by prove_up)
      (H.finSeq_mem hsub hs) hβ hc'.1
    rw [hc'.2, H.app_finSeq hsub hs (j' := lam (Vs β) (app j)) fun x hx => app_lam hx] at h1
    exact h1.symm

end ElemMap

end SetModel
