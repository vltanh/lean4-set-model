module

public import SetModel.Embeddings.SetEmbeddings
public import SetModel.Embeddings.Jonsson

/-!
# The Kunen inconsistency

There is no nontrivial elementary embedding of `V_{α+2}` in itself. The argument is the one
attributed to Kunen, by the function of Erdős and Hajnal on infinite sequences, carried out inside
`V_{α+2}`.

Let `j` be nontrivial, let `κ` be its critical point and let `β` be the largest limit ordinal below
`α + 2`. Then `κ < β` and `j(β) = β`; Kunen's argument takes the supremum of the critical sequence
for `β`. Let `F` be the set of sequences for `β`, which belongs to `V_{β+2}`. By elementarity,
`j(F)` has the same property for the injection `j ↾ β`, so `κ` is the value `s(0)` of a sequence `s`
in `j(F)` with `s(k) = j(t(k))` for all `k > 0`, for a sequence `t` of elements of `β`. By
elementarity some `s'` in `F` agrees with `t` except at `0`, and then `j(s')` agrees with `s` except
at `0`. Hence `κ = j(s'(0))`, but `κ` is not in the range of `j`.

## References

* K. Kunen, *Elementary embeddings and infinitary combinatorics*, J. Symbolic Logic 36 (1971),
  407–413.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

section Predicates

variable {V : Type u} [L.Structure V] [IsZF V]

/-- `g` is an injection of `b` in itself. -/
def IsInjOn (g b : V) : Prop :=
  IsFunc g b b ∧ ∀ x, x ∈ b → ∀ y, y ∈ b → (∃ v, v ∈ b ∧ v = app g x ∧ v = app g y) → x = y

theorem D0.isInjOn {n : ℕ} {g b : ∀ A : ZModel.{u}, (Fin n → A) → A} (hg : Vr g) (hb : Vr b) :
    D0 fun A c => IsInjOn (g A c) (b A c) := by
  refine D0.and (.isFunc hg hb hb) (D0.ball hb (D0.ball hb.init (D0.imp (D0.bex hb.init.init
    (D0.and (.eqApp hg.init.init.init ?_ ?_) (.eqApp hg.init.init.init ?_ ?_))) (.eq ?_ ?_))))
  all_goals exact ⟨_, fun _ _ => rfl⟩

/-- The value `s(k)` is in the range of the function `g` on `b`. -/
def IsValueOf (b s g k : V) : Prop := ∃ x, x ∈ b ∧ ∃ v, v ∈ b ∧ v = app s k ∧ v = app g x

theorem D0.isValueOf {n : ℕ} {b s g k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hb : Vr b) (hs : Vr s)
    (hg : Vr g) (hk : Vr k) : D0 fun A c => IsValueOf (b A c) (s A c) (g A c) (k A c) := by
  refine D0.bex hb (D0.bex hb.init (D0.and (.eqApp hs.init.init hk.init.init ?_)
    (.eqApp hg.init.init ?_ ?_)))
  all_goals exact ⟨_, fun _ _ => rfl⟩

/-- Every element of `b` is the value `s(0)` of some `s` in `F` whose other values are in the range
of `g`, if `g` is an injection of `b` in itself. The parameters `w` and `z` are `ω` and `0`. -/
def TakesValues (F b w z g : V) : Prop :=
  IsInjOn g b → ∀ y, y ∈ b → ∃ s, s ∈ F ∧ y = app s z ∧ ∀ k, k ∈ w → k = z ∨ IsValueOf b s g k

theorem D0.takesValues : D0 fun (A : ZModel.{u}) (c : Fin 5 → A) =>
    TakesValues (c 0) (c 1) (c 2) (c 3) (c 4) := by
  refine D0.imp (D0.isInjOn ?_ ?_) (D0.ball ?_ (D0.bex ?_ (D0.and (.eqApp ?_ ?_ ?_)
    (D0.ball ?_ (D0.or (.eq ?_ ?_) (D0.isValueOf ?_ ?_ ?_ ?_))))))
  all_goals exact ⟨_, fun _ _ => rfl⟩

/-- The sequences `s` and `t` agree except possibly at `z`. -/
def AgreeOff (b w z s t : V) : Prop :=
  ∀ k, k ∈ w → k = z ∨ ∃ v, v ∈ b ∧ v = app s k ∧ v = app t k

theorem D0.agreeOff {n : ℕ} {b w z s t : ∀ A : ZModel.{u}, (Fin n → A) → A} (hb : Vr b) (hw : Vr w)
    (hz : Vr z) (hs : Vr s) (ht : Vr t) :
    D0 fun A c => AgreeOff (b A c) (w A c) (z A c) (s A c) (t A c) :=
  .ball (P := fun A c k => k = z A c ∨ ∃ v, v ∈ b A c ∧ v = app (s A c) k ∧ v = app (t A c) k) hw
    (.or (.eq ⟨_, fun _ _ => rfl⟩ hz.init) (.bex hb.init
      (.and (.eqApp hs.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
        (.eqApp ht.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))

/-- The value `s(0)` of the sequences `s` in `F` depends only on the other values. -/
def IsValued (F b w z : V) : Prop :=
  ∀ s, s ∈ F → ∀ t, t ∈ F → AgreeOff b w z s t → ∃ v, v ∈ b ∧ v = app s z ∧ v = app t z

theorem D0.isValued : D0 fun (A : ZModel.{u}) (c : Fin 4 → A) =>
    IsValued (c 0) (c 1) (c 2) (c 3) := by
  unfold IsValued
  refine D0.ball ?_ (D0.ball ?_ (D0.imp (D0.agreeOff ?_ ?_ ?_ ?_ ?_) ?_))
  all_goals prove_d0

/-- Some sequence in `F` agrees with `t` except possibly at `z`. -/
def HasAgreeing (F b w z t : V) : Prop := ∃ s, s ∈ F ∧ AgreeOff b w z s t

theorem D0.hasAgreeing : D0 fun (A : ZModel.{u}) (c : Fin 5 → A) =>
    HasAgreeing (c 0) (c 1) (c 2) (c 3) (c 4) := by
  unfold HasAgreeing
  refine D0.bex ?_ (D0.agreeOff ?_ ?_ ?_ ?_ ?_)
  all_goals prove_d0

end Predicates

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The largest limit ordinal below `α` is fixed by the elementary embeddings of `V_α` in itself. -/
theorem exists_isLim_fixed {α κ j : V} (hα : IsOrd α) (h : SetEmb j (Vs (succ α)) (Vs (succ α)))
    (hκ : κ ∈ succ α) (hl : IsLim κ) :
    ∃ β, β ∈ succ α ∧ IsLim β ∧ app j β = β ∧ ∀ γ, γ ∈ succ α → IsLim γ → γ ⊆ β := by
  have hαs := hα.succ
  have hT := isTrans_Vs hαs
  have hmem : ∀ γ, γ ∈ sep (succ α) (fun γ => IsLim γ) ↔ γ ∈ succ α ∧ IsLim γ := fun γ => mem_sep
  have hsub : ∀ γ, γ ∈ succ α → IsLim γ → γ ⊆ sUnion (sep (succ α) fun γ => IsLim γ) :=
    fun γ hγ hγl z hz => mem_sUnion.2 ⟨γ, (hmem γ).2 ⟨hγ, hγl⟩, hz⟩
  have hO : IsOrd (sUnion (sep (succ α) fun γ => IsLim γ)) :=
    isOrd_sUnion fun γ hγ => ((hmem γ).1 hγ).2.1
  have hl' : IsLim (sUnion (sep (succ α) fun γ => IsLim γ)) :=
    ⟨hO, ⟨∅, hsub κ hκ hl _ (empty_mem_lim hl)⟩, fun ξ hξ => by
      obtain ⟨γ, hγ, hξ⟩ := mem_sUnion.1 hξ
      exact mem_sUnion.2 ⟨γ, hγ, ((hmem γ).1 hγ).2.2.2 ξ hξ⟩⟩
  have hβ : sUnion (sep (succ α) fun γ => IsLim γ) ∈ succ α :=
    (hO.mem_succ_iff hα).2 fun z hz => by
      obtain ⟨γ, hγ, hz⟩ := mem_sUnion.1 hz
      exact ((((hmem γ).1 hγ).2.1.mem_succ_iff hα).1 ((hmem γ).1 hγ).1) z hz
  generalize sUnion (sep (succ α) fun γ => IsLim γ) = β at *
  have hβV := (ord_mem_Vs_iff hαs hO).2 hβ
  have hjV := h.func.app_mem hβV
  have hjl := h.isLim hT hT hβV hl'
  have hjβ := (ord_mem_Vs_iff hαs hjl.1).1 hjV
  refine ⟨β, hβ, hl', Subset.antisymm (hsub _ hjβ hjl) ?_, hsub⟩
  exact (h.all_d0_iff hT hT (P := fun _ c x => IsLim x → ∀ z, z ∈ x → z ∈ c 0)
    (.imp (.isLim ⟨_, fun _ _ => rfl⟩) (by simp only [Fin.init]; prove_d0)) ![β] fun i => by
      fin_cases i; exact hβV).2 (fun x hx hxl => hsub x ((ord_mem_Vs_iff hαs hxl.1).1 hx) hxl)
    β hβV hl'

/-- **The Kunen inconsistency** (`kunen:inconsistency`): an elementary embedding of `V_{α+2}` in
itself is the identity. -/
theorem kunen_inconsistency {α j : V} (hα : IsOrd α)
    (hj : IsElemEmb j (Vs (succ (succ α))) (Vs (succ (succ α)))) :
    ∀ x, x ∈ Vs (succ (succ α)) → app j x = x := by
  by_contra hcon
  have h := hj.setEmb
  have hα1 := hα.succ
  have hα2 := hα1.succ
  have hT := isTrans_Vs hα2
  obtain ⟨κ, hκ, hκO, hc⟩ := exists_crit hα2 h (by push Not at hcon; exact hcon)
  have hκV := (ord_mem_Vs_iff hα2 hκO).2 hκ
  obtain ⟨hκl, hωκ⟩ := h.isLim_crit hT hT hκO hκV hc
  obtain ⟨β, hβ, hβl, hjβ, hβm⟩ := exists_isLim_fixed hα1 h hκ hκl
  have hβO := hβl.1
  have hβV := (ord_mem_Vs_iff hα2 hβO).2 hβ
  have hjκ : app j κ ⊆ β := hβm _
    ((ord_mem_Vs_iff hα2 (h.isOrd hT hT hκV hκO)).1 (h.func.app_mem hκV)) (h.isLim hT hT hκV hκl)
  have hκβ : κ ∈ β := hjκ κ hc.2
  have hωβ : (omega : V) ⊆ β := fun k hk => hβO.trans (hωκ k hk) hκβ
  -- sets of small rank
  have hβα : β ∈ succ α := by
    rcases mem_succ.1 hβ with h1 | rfl
    · exact h1
    · exact (mem_irrefl _ (hβl.2.2 α (mem_succ.2 (.inr rfl)))).elim
  have hsub1 : ∀ {x}, x ⊆ Vs β → x ∈ Vs (succ α) := fun hx => mem_Vs'.2 ⟨β, hβα, hx⟩
  have hsub2 : ∀ {x}, x ⊆ Vs β → x ∈ Vs (succ (succ α)) := fun hx => mem_Vs'.2 ⟨β, hβ, hx⟩
  have hordV : ∀ {ξ}, ξ ∈ β → ξ ∈ Vs β := fun hξ => ord_mem_Vs hβl hξ
  have hβM : ∀ {ξ}, ξ ∈ β → ξ ∈ Vs (succ (succ α)) := fun hξ => hT _ hβV _ hξ
  have hprod : ∀ {f a b : V}, IsFunc f a b → a ⊆ β → b ⊆ β → f ⊆ Vs β := fun hf ha hb p hp => by
    obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 (hf.1 p hp)
    exact opair_mem_Vs hβl (hordV (ha _ hx)) (hordV (hb _ hy))
  have hωM : (omega : V) ∈ Vs (succ (succ α)) := hsub2 fun k hk => hordV (hωβ k hk)
  have h0M : (∅ : V) ∈ Vs (succ (succ α)) := hβM (hωβ _ empty_mem_omega)
  have hjω := h.omega hT hT hωM
  have hj0 := h.empty hT hT h0M
  have hjk : ∀ k, k ∈ (omega : V) → app j k = k := fun k hk => hc.1 k (hωκ k hk)
  have hjβm : ∀ {ξ}, ξ ∈ β → app j ξ ∈ β := fun hξ => by
    have := (h.mem_iff_mem hT hT (hβM hξ) hβV).2 hξ
    rwa [hjβ] at this
  -- the set of sequences
  obtain ⟨F, hFs, hF1, hF2⟩ := exists_jonsson (X := β) (hωβ _ empty_mem_omega)
    (hωβ _ (succ_mem_omega empty_mem_omega)) (succ_ne_empty (∅ : V)).symm
  have hFM : F ∈ Vs (succ (succ α)) := mem_Vs'.2 ⟨succ α, mem_succ.2 (.inr rfl), fun s hs =>
    hsub1 (hprod (mem_funcs.1 (hFs s hs)) hωβ (Subset.refl _))⟩
  have hFβ : ∀ {s k}, s ∈ F → k ∈ (omega : V) → app s k ∈ β := fun hs hk =>
    (mem_funcs.1 (hFs _ hs)).app_mem hk
  have hV1 : IsValued (app j F) β omega ∅ := by
    have := (h.d0_iff hT hT D0.isValued ![F, β, omega, ∅] fun i => by
      fin_cases i <;> [exact hFM; exact hβV; exact hωM; exact h0M]).2 fun s hs t ht hst => ⟨app s ∅,
        hFβ hs empty_mem_omega, rfl, hF1 s hs t ht fun k hk h0 => by
          obtain ⟨v, -, h1, h2⟩ := (hst k hk).resolve_left h0
          exact h1.symm.trans h2⟩
    change IsValued (app j F) (app j β) (app j omega) (app j ∅) at this
    rwa [hjβ, hjω, hj0] at this
  have hV2 : ∀ g, g ∈ Vs (succ (succ α)) → TakesValues (app j F) β omega ∅ g := fun g hg => by
    have := (h.all_d0_iff hT hT (P := fun _ c x => TakesValues (c 0) (c 1) (c 2) (c 3) x)
      D0.takesValues ![F, β, omega, ∅] fun i => by
        fin_cases i <;> [exact hFM; exact hβV; exact hωM; exact h0M]).2 (fun g _ hgi y hy => by
          obtain ⟨s, hs, h1, h2⟩ := hF2 g ⟨hgi.1, fun a b ha hb e =>
            hgi.2 a ha b hb ⟨_, hgi.1.app_mem ha, rfl, e⟩⟩ y hy
          refine ⟨s, hs, h1.symm, fun k hk => ?_⟩
          by_cases h0 : k = ∅
          · exact .inl h0
          · obtain ⟨x, hx, e⟩ := h2 k hk h0
            exact .inr ⟨x, hx, _, hFβ hs hk, rfl, e⟩) g hg
    change TakesValues (app j F) (app j β) (app j omega) (app j ∅) g at this
    rwa [hjβ, hjω, hj0] at this
  -- the critical point is a value for the injection `j ↾ β`
  have hg : IsFunc (lam β fun ξ => app j ξ) β β :=
    (isFn_lam β).isFunc fun ξ hξ => by rw [app_lam hξ]; exact hjβm hξ
  obtain ⟨s, hs, hs0, hsk⟩ := hV2 _ (hsub2 (hprod hg (Subset.refl _) (Subset.refl _)))
    ⟨hg, fun x hx y hy ⟨v, _, h1, h2⟩ => by
      rw [app_lam hx] at h1; rw [app_lam hy] at h2
      exact h.inj hT hT (hβM hx) (hβM hy) (h1.symm.trans h2)⟩ κ hκβ
  -- the sequence of the preimages
  obtain ⟨t, ht, htv⟩ := exists_fn (R := fun k x => x ∈ β ∧ (k = ∅ ∨ app s k = app j x)) (omega : V)
    fun k hk => by
      rcases hsk k hk with h0 | ⟨x, hx, v, -, h1, h2⟩
      · exact ⟨∅, hωβ _ empty_mem_omega, .inl h0⟩
      · rw [app_lam hx] at h2
        exact ⟨x, hx, .inr (h1.symm.trans h2)⟩
  have htf : IsFunc t omega β := ht.isFunc fun k hk => (htv k hk).1
  have htM := hsub2 (hprod htf hωβ (Subset.refl _))
  have hjt : ∀ {t k}, IsFunc t omega β → k ∈ (omega : V) →
      app (app j t) k = app j (app t k) := fun {t k} htf hk => by
    rw [h.app hT hT (hsub2 (hprod htf hωβ (Subset.refl _))) (hβM (hωβ k hk))
      (hβM (htf.app_mem hk)), hjk k hk]
  have hag : HasAgreeing F β omega ∅ t := by
    refine (h.d0_iff hT hT D0.hasAgreeing ![F, β, omega, ∅, t] fun i => by
      fin_cases i <;> [exact hFM; exact hβV; exact hωM; exact h0M; exact htM]).1 ?_
    change HasAgreeing (app j F) (app j β) (app j omega) (app j ∅) (app j t)
    rw [hjβ, hjω, hj0]
    refine ⟨s, hs, fun k hk => (htv k hk).2.imp_right fun h1 => ⟨_, hjβm (htv k hk).1, h1.symm, ?_⟩⟩
    exact (hjt htf hk).symm
  obtain ⟨s', hs', hst⟩ := hag
  have hs'f := mem_funcs.1 (hFs s' hs')
  obtain ⟨v, -, h1, h2⟩ := hV1 s hs (app j s')
    ((h.mem_iff_mem hT hT (hsub2 (hprod hs'f hωβ (Subset.refl _))) hFM).2 hs') fun k hk => by
      rcases hst k hk with h0 | ⟨v, hv, h1, h2⟩
      · exact .inl h0
      · rcases (htv k hk).2 with h0 | h3
        · exact .inl h0
        · exact .inr ⟨app j v, hjβm hv, by rw [h3, h2], by rw [hjt hs'f hk, h1]⟩
  rw [hjt hs'f empty_mem_omega, ← hs0.trans h1.symm] at h2
  -- the critical point is not in the range of `j`
  have hξ := hFβ hs' empty_mem_omega
  generalize app s' ∅ = ξ at h2 hξ
  rcases (hβO.mem hξ).trichotomy hκO with h3 | rfl | h3
  · rw [hc.1 ξ h3] at h2; exact mem_irrefl κ (h2 ▸ h3)
  · have h4 := hc.2
    rw [← h2] at h4
    exact mem_irrefl _ h4
  · have := (h.mem_iff_mem hT hT hκV (hβM hξ)).2 h3
    rw [← h2] at this
    exact mem_asymm this hc.2

end SetModel
