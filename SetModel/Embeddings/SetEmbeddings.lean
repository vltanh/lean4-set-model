module

public import SetModel.Embeddings.PredicateSatisfaction
public import SetModel.SetTheory.LevyLevels
public import SetModel.SetTheory.WoodinEmbeddings
public import SetModel.SetTheory.Delta0Embeddings

/-!
# Elementary embeddings between transitive sets

Transfer of bounded formulas, and of universal closures of bounded formulas, along an elementary
embedding `j` between transitive sets. A nontrivial elementary embedding of `V_α` in itself has a
critical point (`exists_crit`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {j M N : V}

/-- An elementary embedding between transitive sets preserves the formulas `∀ x, φ` with a bounded
formula `φ`, where the variable `x` ranges over the sets. -/
theorem SetEmb.all_d0_iff (h : SetEmb j M N) (hM : IsTrans M) (hN : IsTrans N)
    {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (hP : D0 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n)))
    (c : Fin n → V) (hc : ∀ i, c i ∈ M) :
    (∀ x, x ∈ N → P ⟨V⟩ (fun i => app j (c i)) x) ↔ ∀ x, x ∈ M → P ⟨V⟩ c x := by
  obtain ⟨φ, hφ, h1⟩ := hP
  have key : ∀ {M : V}, IsTrans M → ∀ c : Fin n → V, (∀ i, c i ∈ M) →
      (RIn M (∀' φ) c ↔ ∀ x, x ∈ M → P ⟨V⟩ c x) := fun {M} hM c hc => by
    refine forall_congr' fun x => imp_congr_right fun hx => ?_
    rw [rIn_iff_of_delta0 hM hφ (Fin.lastCases (by simpa using hx) fun i => by simpa using hc i)]
    refine (h1 ⟨V⟩ _).symm.trans ?_
    simp
  rw [← key hM c hc, ← key hN _ fun i => h.func.app_mem (hc i)]
  exact h.rIn _ c hc

section Maps

variable (h : SetEmb j M N) (hM : IsTrans M) (hN : IsTrans N)

include h hM hN

theorem SetEmb.mem_iff_mem {x y : V} (hx : x ∈ M) (hy : y ∈ M) :
    app j x ∈ app j y ↔ x ∈ y :=
  h.d0_iff hM hN (P := fun _ c => c 0 ∈ c 1) (by prove_d0) ![x, y] fun i => by
    fin_cases i <;> [exact hx; exact hy]

theorem SetEmb.inj {x y : V} (hx : x ∈ M) (hy : y ∈ M) (e : app j x = app j y) :
    x = y :=
  (h.d0_iff hM hN (P := fun _ c => c 0 = c 1) (by prove_d0) ![x, y] fun i => by
    fin_cases i <;> [exact hx; exact hy]).1 e

theorem SetEmb.subset {x y : V} (hx : x ∈ M) (hy : y ∈ M) (e : x ⊆ y) :
    app j x ⊆ app j y :=
  (h.d0_iff hM hN (P := fun _ c => ∀ z, z ∈ c 0 → z ∈ c 1) (by prove_d0) ![x, y] fun i => by
    fin_cases i <;> [exact hx; exact hy]).2 e

theorem SetEmb.isTrans {x : V} (hx : x ∈ M) (e : IsTrans x) : IsTrans (app j x) :=
  (h.d0_iff hM hN (P := fun _ c => ∀ y, y ∈ c 0 → ∀ z, z ∈ y → z ∈ c 0) (by prove_d0) ![x]
    fun i => by fin_cases i; exact hx).2 e

theorem SetEmb.isOrd {x : V} (hx : x ∈ M) (e : IsOrd x) : IsOrd (app j x) :=
  ⟨h.isTrans hM hN hx e.1, (h.d0_iff hM hN
    (P := fun _ c => ∀ y, y ∈ c 0 → ∀ z, z ∈ y → ∀ w, w ∈ z → w ∈ y) (by prove_d0) ![x]
    fun i => by fin_cases i; exact hx).2 e.2⟩

theorem SetEmb.isLim {x : V} (hx : x ∈ M) (e : IsLim x) : IsLim (app j x) :=
  (h.d0_iff hM hN (P := fun _ c => IsLim (c 0)) (.isLim ⟨_, fun _ _ => rfl⟩) ![x]
    fun i => by fin_cases i; exact hx).2 e

theorem SetEmb.empty (h0 : (∅ : V) ∈ M) : app j ∅ = ∅ :=
  eq_empty_iff.2 ((h.d0_iff hM hN (P := fun _ c => ∀ y, y ∉ c 0) (.isEmpty ⟨_, fun _ _ => rfl⟩)
    ![∅] fun i => by fin_cases i; exact h0).2 notMem_empty)

theorem SetEmb.omega (h0 : (omega : V) ∈ M) : app j omega = SetModel.omega :=
  (h.d0_iff hM hN (P := fun _ c => c 0 = SetModel.omega) (by prove_d0) ![SetModel.omega]
    fun i => by fin_cases i; exact h0).2 rfl

theorem SetEmb.succ {x : V} (hx : x ∈ M) (hx' : SetModel.succ x ∈ M) :
    app j (SetModel.succ x) = SetModel.succ (app j x) :=
  (h.d0_iff hM hN (P := fun _ c => c 1 = SetModel.succ (c 0))
    (.isSucc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ![x, SetModel.succ x]
    fun i => by fin_cases i <;> [exact hx; exact hx']).2 rfl

theorem SetEmb.app {f x : V} (hf : f ∈ M) (hx : x ∈ M)
    (hfx : SetModel.app f x ∈ M) :
    SetModel.app j (SetModel.app f x) = SetModel.app (SetModel.app j f) (SetModel.app j x) :=
  (h.d0_iff hM hN (P := fun _ c => c 2 = SetModel.app (c 0) (c 1)) (by prove_d0)
    ![f, x, SetModel.app f x]
    fun i => by fin_cases i <;> [exact hf; exact hx; exact hfx]).2 rfl

end Maps

/-! ### Embeddings of a rank-initial segment in itself -/

/-- The function `f` from `t` to `b` increases along membership. -/
def IsRankFn (f t b : V) : Prop :=
  IsFunc f t b ∧ ∀ y, y ∈ t → ∀ z, z ∈ y → app f z ∈ app f y

theorem D0.isRankFn {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) (hg : Vr g)
    (hh : Vr h) : D0 fun A c => IsRankFn (f A c) (g A c) (h A c) :=
  .and (.isFunc hf hg hh) (.ball (P := fun A c y => ∀ z, z ∈ y → app (f A c) z ∈ app (f A c) y) hg
    (.ball ⟨_, fun _ _ => rfl⟩ (.appMemApp hf.init.init ⟨_, fun _ _ => rfl⟩ hf.init.init
      ⟨_, fun _ _ => rfl⟩)))

/-- Every element of `v` belongs to a transitive element of `v` that has a function in `v` with
values in `b` that increases along membership. -/
def RankClosed (v b : V) : Prop :=
  ∀ x, x ∈ v → ∃ t, t ∈ v ∧ x ∈ t ∧ (∀ y, y ∈ t → ∀ z, z ∈ y → z ∈ t) ∧
    ∃ f, f ∈ v ∧ IsRankFn f t b

theorem D0.rankClosed : D0 fun (A : ZModel.{u}) (c : Fin 2 → A) => RankClosed (c 0) (c 1) := by
  unfold RankClosed
  refine D0.ball ?_ (D0.bex ?_ (D0.and ?_ (D0.and ?_ (D0.bex ?_ (D0.isRankFn ?_ ?_ ?_)))))
  all_goals prove_d0

theorem rankClosed_Vs {β : V} (hl : IsLim β) : RankClosed (Vs β) β := fun x hx => by
  have hr : succ (rk x) ∈ β := hl.2.2 _ ((mem_Vs hl.1).1 hx)
  have hrO := (isOrd_rk x).succ
  obtain ⟨t, htV, hxt, hT, hrk⟩ : ∃ t, t ∈ Vs β ∧ x ∈ t ∧ IsTrans t ∧
      ∀ y, y ∈ t → rk y ∈ succ (rk x) :=
    ⟨Vs (succ (rk x)), Vs_mem_Vs hl hr, mem_Vs_succ_rk x, isTrans_Vs hrO,
      fun y hy => (mem_Vs hrO).1 hy⟩
  obtain ⟨f, hf, ha⟩ : ∃ f, IsFn f t ∧ ∀ y, y ∈ t → app f y = rk y :=
    ⟨lam t rk, isFn_lam _, fun y hy => app_lam hy⟩
  refine ⟨t, htV, hxt, hT, f, ?_, hf.isFunc fun y hy => ?_, fun y hy z hz => ?_⟩
  · exact isTrans_mem_Vs hl (hf.isFunc fun y hy => by rw [ha y hy]; exact hrk y hy).1
      (prod_mem_Vs hl htV (ord_mem_Vs hl hr))
  · rw [ha y hy]; exact hl.1.trans (hrk y hy) hr
  · rw [ha y hy, ha z (hT y hy z hz)]; exact rk_mem hz

theorem RankClosed.subset {v β : V} (hβ : IsOrd β) (h : RankClosed v β) : v ⊆ Vs β := fun x hx => by
  obtain ⟨t, -, hxt, ht, f, -, hf, hf'⟩ := h x hx
  have h2 : ∀ y, y ∈ t → rk y ⊆ app f y := fun y => by
    refine mem_induction (P := fun y => y ∈ t → rk y ⊆ app f y) (by prove_def)
      (fun y ih hy => ?_) y
    have hfy := hβ.mem (hf.app_mem hy)
    exact rk_subset hfy fun z hz => (isOrd_rk z).mem_of_subset_of_mem hfy
      (ih z hz (ht y hy z hz)) (hf' y hy z hz)
  exact (mem_Vs hβ).2 ((isOrd_rk x).mem_of_subset_of_mem hβ (h2 x hxt) (hf.app_mem hxt))

theorem Vs_mem_Vs_of_mem {α β : V} (hβ : β ∈ α) : Vs β ∈ Vs α := mem_Vs'.2 ⟨β, hβ, Subset.refl _⟩

theorem mem_Vs_of_subset {α x y : V} (hxy : x ⊆ y) (hy : y ∈ Vs α) : x ∈ Vs α := by
  obtain ⟨β, hβ, h⟩ := mem_Vs'.1 hy
  exact mem_Vs'.2 ⟨β, hβ, Subset.trans hxy h⟩

theorem ord_mem_Vs_iff {α β : V} (hα : IsOrd α) (hβ : IsOrd β) : β ∈ Vs α ↔ β ∈ α := by
  rw [mem_Vs hα, rk_ord hβ]

section

variable {α j : V} (hα : IsOrd α) (h : SetEmb j (Vs α) (Vs α))

include hα h

/-- An elementary embedding of `V_α` in itself that fixes the ordinals fixes the sets `V_β`. -/
theorem app_Vs_eq (hfix : ∀ β, β ∈ α → app j β = β) {β : V} (hβ : β ∈ α) :
    app j (Vs β) = Vs β := by
  have hT := isTrans_Vs hα
  refine (IsOrd.induction (P := fun β => β ∈ α → app j (Vs β) = Vs β) (fun β hβO ih hβ => ?_)
    (hα.mem hβ)) hβ
  have hVβ := Vs_mem_Vs_of_mem hβ
  rcases hβO.cases with rfl | ⟨γ, hγ, rfl⟩ | hl
  · have h0 : Vs (∅ : V) = ∅ := eq_empty_iff.2 fun z hz => by
      obtain ⟨β, hβ, -⟩ := mem_Vs'.1 hz; exact notMem_empty _ hβ
    rw [h0] at hVβ ⊢
    exact h.empty hT hT hVβ
  · have hγs : γ ∈ succ γ := mem_succ.2 (.inr rfl)
    have hγα := hα.trans hγs hβ
    have hVγ := Vs_mem_Vs_of_mem hγα
    have h1 := (h.all_d0_iff hT hT (P := fun _ c x => x ∈ c 0 ↔ ∀ z, z ∈ x → z ∈ c 1)
      (by simp only [Fin.init]; prove_d0) ![Vs (succ γ), Vs γ] fun i => by
        fin_cases i <;> [exact hVβ; exact hVγ]).2 fun x _ => by
          change x ∈ Vs (succ γ) ↔ x ⊆ Vs γ
          rw [Vs_succ hγ, mem_power]
    refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · have h2 := (h1 x (hT _ (h.func.app_mem hVβ) x hx)).1 hx
      change ∀ z, z ∈ x → z ∈ app j (Vs γ) at h2
      rw [ih γ hγs hγα] at h2
      rw [Vs_succ hγ]; exact mem_power.2 h2
    · refine (h1 x (hT _ hVβ x hx)).2 ?_
      change ∀ z, z ∈ x → z ∈ app j (Vs γ)
      rw [ih γ hγs hγα]
      rw [Vs_succ hγ] at hx
      exact mem_power.1 hx
  · have h1 : RankClosed (app j (Vs β)) (app j β) :=
      (h.d0_iff hT hT D0.rankClosed ![Vs β, β] fun i => by
        fin_cases i <;> [exact hVβ; exact (ord_mem_Vs_iff hα hβO).2 hβ]).2 (rankClosed_Vs hl)
    rw [hfix β hβ] at h1
    refine Subset.antisymm (h1.subset hβO) fun x hx => ?_
    obtain ⟨γ, hγ, hxγ⟩ := mem_Vs'.1 hx
    have hγ' := hl.2.2 γ hγ
    have h2 : Vs (succ γ) ∈ app j (Vs β) := by
      rw [← ih _ hγ' (hα.trans hγ' hβ)]
      exact (h.mem_iff_mem hT hT (Vs_mem_Vs_of_mem (hα.trans hγ' hβ)) hVβ).2 (Vs_mem_Vs hl hγ')
    refine h.isTrans hT hT hVβ (isTrans_Vs hβO) _ h2 x ?_
    rw [Vs_succ (hβO.mem hγ)]; exact mem_power.2 hxγ

/-- An elementary embedding of `V_α` in itself that fixes the ordinals is the identity. -/
theorem app_eq_of_fix_ord (hfix : ∀ β, β ∈ α → app j β = β) {x : V} (hx : x ∈ Vs α) :
    app j x = x := by
  have hT := isTrans_Vs hα
  have key : ∀ β, IsOrd β → β ∈ α → ∀ x, x ∈ Vs α → x ⊆ Vs β → app j x = x := fun β hβ => by
    refine IsOrd.induction (P := fun β => β ∈ α → ∀ x, x ∈ Vs α → x ⊆ Vs β → app j x = x)
      (fun β hβO ih hβ x hx hxβ => ?_) hβ
    have hVβ := Vs_mem_Vs_of_mem hβ
    have h1 : ∀ z, z ∈ Vs β → app j z = z := fun z hz => by
      obtain ⟨γ, hγ, hzγ⟩ := mem_Vs'.1 hz
      exact ih γ hγ (hα.trans hγ hβ) z (hT _ hVβ z hz) hzγ
    have h2 : app j x ⊆ Vs β := by
      rw [← app_Vs_eq hα h hfix hβ]; exact h.subset hT hT hx hVβ hxβ
    refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · have hzβ := h2 z hz
      rw [← h1 z hzβ] at hz
      exact (h.mem_iff_mem hT hT (hT _ hVβ z hzβ) hx).1 hz
    · rw [← h1 z (hxβ z hz)]
      exact (h.mem_iff_mem hT hT (hT _ hx z hz) hx).2 hz
  obtain ⟨β, hβ, hxβ⟩ := mem_Vs'.1 hx
  exact key β (hα.mem hβ) hβ x hx hxβ

/-- A nontrivial elementary embedding of `V_α` in itself has a critical point. -/
theorem exists_crit (hne : ∃ x, x ∈ Vs α ∧ app j x ≠ x) : ∃ κ, κ ∈ α ∧ IsOrd κ ∧ IsCrit j κ := by
  have hT := isTrans_Vs hα
  have h1 : ∃ β, β ∈ α ∧ app j β ≠ β := by
    by_contra h1
    obtain ⟨x, hx, hne⟩ := hne
    exact hne (app_eq_of_fix_ord hα h (fun β hβ => by
      by_contra h2; exact h1 ⟨β, hβ, h2⟩) hx)
  obtain ⟨κ, hκ, hκj, hmin⟩ := exists_minimal (x := α) (P := fun β => app j β ≠ β) h1
  have hκO := hα.mem hκ
  have hκV := (ord_mem_Vs_iff hα hκO).2 hκ
  have h2 : ∀ β, β ∈ κ → app j β = β := fun β hβ => by
    by_contra h2; exact hmin β hβ (hα.trans hβ hκ) h2
  refine ⟨κ, hκ, hκO, h2, ?_⟩
  have hjO := h.isOrd hT hT hκV hκO
  rcases hκO.trichotomy hjO with h3 | h3 | h3
  · exact h3
  · exact (hκj h3.symm).elim
  · exact (hκj (h.inj hT hT (h.func.app_mem hκV) hκV (h2 _ h3))).elim

end

/-! ### Small subsets, and transitivity of the rank-initial segments -/

section Small

variable {V : Type u} [L.Structure V] [IsZF V]

/-- `P` contains every subset `s` of `l` in `v` that is the image of some `α ∈ κ` under a function
in `v`. -/
def ContainsSmall (v P l κ : V) : Prop :=
  ∀ s, s ∈ v → ∀ α, α ∈ κ → ∀ f, f ∈ v → (∀ y, y ∈ s → y ∈ l) →
    (∀ y, y ∈ s → ∃ ξ, ξ ∈ α ∧ y = app f ξ) → s ∈ P

theorem D0.containsSmall : D0 fun (A : ZModel.{u}) (c : Fin 4 → A) =>
    ContainsSmall (c 0) (c 1) (c 2) (c 3) := by
  unfold ContainsSmall; prove_d0

theorem isTrans_Vs_of_any (α : V) : SetModel.IsTrans (Vs α) :=
  mem_induction (P := fun α => SetModel.IsTrans (Vs α)) (by prove_def) (fun α ih x hx z hz => by
    obtain ⟨β, hβ, h⟩ := mem_Vs'.1 hx
    exact mem_Vs'.2 ⟨β, hβ, ih β hβ z (h z hz)⟩) α

end Small

end SetModel
